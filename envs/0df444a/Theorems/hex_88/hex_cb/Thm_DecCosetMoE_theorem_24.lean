-- Prove2me | Theorems.hex_88.hex_cb.Thm_DecCosetMoE_theorem_24
-- name    : DecCosetMoE.theorem_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:06:39.815034+00:00
-- url     : https://prove2.me/theorems/88cb2055-b1bd-51be-b9d7-5bf1cdc9a36d
-- title:
--   Theorem 24 (Correlated UPO from iO and LWE)
-- statement:
--   Assume post-quantum iO and the quantum hardness of LWE. For every constant $c>0$ and every polynomial-size keyed circuit class $\{C_k:\{0,1\}^{\ell_{in}}\to\{0,1\}^{\ell_{out}}\}$ with $\ell_{in}(\lambda)\ge\lambda^c$ there is a UPO scheme for the class satisfying $\lambda^c$-entropic correlated UPO security. Moreover, for the special case of IDU-generalized UPO security, LWE can be replaced with post-quantum one-way functions.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: the quantum hardness of LWE (never defined in the paper) → LWELossy: the conclusion of Theorem 11 (injective/lossy families with ℓimg ≤ λ^{2c/3} for every c > 0 and polynomially bounded ℓin ≥ λ^c); reason: the paper uses LWE only through Theorem 11 (p. 26); LWE implies LWELossy by Theorem 11, so the Lean statement implies the printed one
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: GenPuncture / Correlated-Puncture with all circuits "padded to the same size" (pp. 58–59) → a puncturing kit: deterministic polynomial-time constructions with the functionality of eqs. (64), (67), outputs of one common size for replacement circuits of bounded size, correlated puncturing with b_B = b_C = 0 (resp. 1) equal to the padded base circuit (resp. GenPuncture); reason: the paper treats these circuits as canonical; Lemma 9's proof uses the two identities
--   - reading: "for every constant c > 0 … ℓin ≥ λ^c for some constant c > 0 … λ^c-entropic" → one constant c throughout; reason: the construction fixes c (§10.1); the two occurrences are the same constant
--   - generalization: a UPO scheme for C (correct on the C_k and the punctured circuits) → a UPO scheme correct on every circuit {0,1}^{ℓin} → {0,1}^{ℓout}, secure with respect to every valid puncturing kit for C with polynomial padded size; reason: the paper's supported class is contained in these circuits; the kit is canonical in the paper
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 24, p. 82

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 24 (Correlated UPO from iO and LWE)** (arXiv:2608.18841v2, Theorem 24, p. 82).
Assume post-quantum secure iO and the quantum hardness of LWE (read as the injective/lossy
functions it yields, Theorem 11). Then for every constant `c > 0` and every polynomial-size keyed
circuit class `C = {C_k : {0,1}^{ℓin} → {0,1}^{ℓout}}` with `ℓin(λ) ≥ λ^c`, there is a UPO scheme
for `C` (correct on all circuits `X_λ → Y_λ`) satisfying `λ^c`-entropic correlated UPO security
(with respect to any valid puncturing kit for `C` with polynomial padded size). Moreover, for the
special case of IDU-generalized UPO security, LWE can be replaced with post-quantum one-way
functions. -/
theorem theorem_24 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) :
    (LWELossy G → ∀ c : ℝ, 0 < c → ∀ K : KeyedClass, K.PolySize → PolyBounded K.lin →
      PolyBounded K.lout → (∀ lam : ℕ, (lam : ℝ) ^ c ≤ K.lin lam) →
      ∀ P : PunctKit, P.Valid K.lin → P.Fits K → PolyBounded P.size →
        ∃ U : UPOScheme, U.IsUPO G (allCircs K.lin K.lout) ∧
          CorrUPOSecure G U K P fun lam => (lam : ℝ) ^ c) ∧
    (OWFExists G → ∀ c : ℝ, 0 < c → ∀ K : KeyedClass, K.PolySize → PolyBounded K.lin →
      PolyBounded K.lout → (∀ lam : ℕ, (lam : ℝ) ^ c ≤ K.lin lam) →
      ∀ P : PunctKit, P.Valid K.lin → P.Fits K → PolyBounded P.size →
        ∃ U : UPOScheme, U.IsUPO G (allCircs K.lin K.lout) ∧
          GenUPOSecure G U K P (diagDist (unifX K.lin))) := by sorry

end DecCosetMoE
