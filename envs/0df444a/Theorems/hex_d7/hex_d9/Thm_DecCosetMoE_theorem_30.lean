-- Prove2me | Theorems.hex_d7.hex_d9.Thm_DecCosetMoE_theorem_30
-- name    : DecCosetMoE.theorem_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:22.608085+00:00
-- url     : https://prove2.me/theorems/d7d97802-02e8-54b8-aacb-7098bcb0fcf5
-- title:
--   Theorem 30 (Pseudorandomness-style copy protection from correlated UPO)
-- statement:
--   Let $\mathrm{Samp}_{PRCP}$ be a correlated pseudorandomness-style challenge sampler and let Circ satisfy two-point pseudorandomness-style puncturing security for $(D_{Circ},\mathrm{Samp}_{PRCP})$. If $\Pi$ satisfies correlated-UPO security for $\mathrm{Samp}_{PRCP}$ and iO-security, then $CP_\Pi$ satisfies pseudorandomness-style copy-protection security for $(D_{Circ},\mathrm{Samp}_{PRCP})$.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - generalization: one fixed universal gate set (implicit) → every gate set G; reason: the statement holds for each gate set, in particular for the fixed one
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: GenPuncture / Correlated-Puncture with all circuits "padded to the same size" (pp. 58–59) → a puncturing kit: deterministic polynomial-time constructions with the functionality of eqs. (64), (67), outputs of one common size for replacement circuits of bounded size, correlated puncturing with b_B = b_C = 0 (resp. 1) equal to the padded base circuit (resp. GenPuncture); reason: the paper treats these circuits as canonical; Lemma 9's proof uses the two identities
--   - reading: "correlated-UPO security for Samp_PRCP" → correlated UPO security in the experiment whose sampler outputs (⊥, x_B, x_C, b_B, b_C, ⊥, ⊥) for (x_B, x_C, b_B, b_C) ← Samp_PRCP; reason: the final reduction of the proof uses exactly this sampler
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 30, p. 97

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 30 (Pseudorandomness-style copy protection from correlated UPO)**
(arXiv:2608.18841v2, Theorem 30, p. 97). Let `Samp_PRCP` be a correlated pseudorandomness-style
challenge sampler and let `Circ` satisfy two-point pseudorandomness-style puncturing security for
`(D_Circ, Samp_PRCP)`. Suppose the UPO scheme `Π` (for the class's circuits padded to a common size)
satisfies correlated-UPO security for `Samp_PRCP` (the correlated UPO sampler with
`z_aux = w_B = w_C = ⊥` induced by it) and iO-security. Then `CP_Π` satisfies pseudorandomness-style
copy-protection security for `(D_Circ, Samp_PRCP)`. -/
theorem theorem_30 (G : GateSet) (K : KeyedClass) (hK : K.PolySize) (Dk Samp Samp' : QAlg G)
    (hDk : ∀ lam, ∀ k ∈ (Dk.outDist noO (unary lam)).support, k ∈ K.keys lam)
    (κ : ℕ → ℝ) (hSamp : PRSampler Samp K.lin κ) (hSamp' : InducedCorrSampler Samp' Samp)
    (punct : BCirc → List Str → BCirc) (sz : ℕ → ℕ) (hpunct : PRPuncturable G K Dk Samp punct sz)
    (U : UPOScheme) (P : PunctKit) (hP : P.Valid K.lin) (hfit : P.Fits K) (hPs : PolyBounded P.size)
    (hU : U.IsUPO G (paddedClass K P)) (hcorr : CorrUPOSecureFor G U K P Samp')
    (hio : IOSecureUPO G U (paddedClass K P)) :
    PRCPSecure G false (cpPi U P) K Dk Samp := by sorry

end DecCosetMoE
