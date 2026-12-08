-- Prove2me | Theorems.hex_81.hex_0c.Thm_DecCosetMoE_theorem_27
-- name    : DecCosetMoE.theorem_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:24.806625+00:00
-- url     : https://prove2.me/theorems/810c990a-69b7-530d-a56b-960bcf4c02d9
-- title:
--   Theorem 27 (Copy protection for compute-and-compare functions)
-- statement:
--   Assume post-quantum iO and the quantum hardness of LWE. Let $\mathrm{Samp}$ be QPT, sampling $(f,y)$ with $f:X_\lambda\to Z_\lambda=\{0,1\}^{\ell_{cc}}$ a polynomial-size circuit and $y\in Z_\lambda$, with $\tilde H_\infty(Y\mid F)\ge\lambda^c$ for some $c>0$; fix distributions $Q_{f,z}$ supported on $f^{-1}(z)$ and suppose the identical-challenge experiment is efficiently realizable. Then the compute-and-compare functions sampled by Samp have a copy-protection scheme satisfying the identical-challenge security of Definition 27. Moreover, if $Y$ given $F=f$ is uniform over $Z_\lambda$ for every $f$ in the support, LWE can be replaced with post-quantum one-way functions.
--
--   Differences from the source:
--   - reading: QPT algorithms and stateful uniform QPT adversaries, taken from [Gol01, NC10] (§3.1) → uniform families of oracle circuits over a gate set G produced by a polynomial-time classical generator (QAlg); B and C receive A's classical output and their challenge as classical input and act only on their register; reason: the paper fixes no model; this is the standard one, and giving B, C A's classical output is equivalent to A copying it into the registers
--   - reading: negligible: f(λ) ≤ 1/n^c for all n ≥ n0 (§3.1) → the published Negligible (nonnegative, eventually ≤ λ^{-c} for every c > 0); reason: the printed 1/n^c is a notation slip for λ^{-c}
--   - reading: a fixed universal gate set (implicit) → every gate set G that is universal and contains H and T exactly (IsStdGateSet); reason: the constructions apply Hadamard transforms and reversible classical computation exactly; Clifford+T is such a gate set
--   - encoding: scheme algorithms are QPT/PPT algorithms (Definitions 13, 23, 32) → a scheme is given by the behaviour of its algorithms, and Efficient asks for QPT algorithms realizing Dec/Eval exactly and GenKey/Enc/Obf within negligible statistical distance; reason: exact uniform sampling from a set whose size is not a power of two (a random subspace) is impossible with a fixed number of coins; this is the standard meaning of efficient sampling
--   - reading: the quantum hardness of LWE (never defined in the paper) → LWELossy: the conclusion of Theorem 11 (injective/lossy families with ℓimg ≤ λ^{2c/3} for every c > 0 and polynomially bounded ℓin ≥ λ^c); reason: the paper uses LWE only through Theorem 11 (p. 26); LWE implies LWELossy by Theorem 11, so the Lean statement implies the printed one
--   - reading: post-quantum one-way functions (not defined in the paper) → IsPQOWF: deterministic polynomial-time f with negligible inversion probability for QPT inverters on uniform inputs; reason: standard definition (§3.1: "one-way functions means post-quantum secure one-way functions")
--   - encoding: classical circuits and their descriptions → the published Boolean circuits PPADSIS.SubexpSIS.Circuit with their injective encoding; subspaces given to algorithms by their reduced row echelon basis; reason: no instance changes
--   - reading: a copy-protection scheme for CC_{f,y} protecting "(f, ρ_y)" (Definition 27) → a compute-and-compare scheme that receives (f, y) and is correct for every circuit f of the shape and every y; reason: the scheme of eq. (111) needs (f, y); a circuit computing CC_{f,y} would hide y
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Theorem 27, p. 94

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-- **Theorem 27 (Copy protection for compute-and-compare functions)** (arXiv:2608.18841v2,
Theorem 27, p. 94). Assume post-quantum iO and the quantum hardness of LWE (read as Theorem 11's
injective/lossy functions). Let `Samp` be a QPT algorithm sampling `(f, y)` with
`f : X_λ → Z_λ = {0,1}^{ℓcc(λ)}` a polynomial-size circuit and `y ∈ Z_λ`, with
`H̃∞(Y | F) ≥ λ^c` for some `c > 0`. Fix distributions `Q_{f,z}` supported on `f^{−1}(z)` as in
Definition 27 and suppose the identical-challenge experiment is efficiently realizable. Then the
compute-and-compare functions sampled by `Samp` have a copy-protection scheme satisfying the
identical-challenge security of Definition 27. Moreover, if `Y` conditioned on `F = f` is uniform
over `Z_λ` for every `f` in the support of `F`, LWE can be replaced with post-quantum one-way
functions. -/
theorem theorem_27 (G : GateSet) (hG : IsStdGateSet G) (hiO : IOExists G) (lin lcc : ℕ → ℕ)
    (hlin : PolyBounded lin) (hlcc : PolyBounded lcc) (Samp : QAlg G)
    (hSamp : ∀ lam, ∀ fy ∈ (Samp.outDist noO (unary lam)).support,
      fy = tup [comp fy 0, comp fy 1] ∧ (comp fy 1).length = lcc lam ∧
      ∃ f : BCirc, decBC (comp fy 0) = some f ∧ allCircs lin lcc lam f)
    (c : ℝ) (hc : 0 < c)
    (hent : ∀ lam : ℕ, (lam : ℝ) ^ c ≤
      avgMinEnt (Samp.outDist noO (unary lam)) (fun ω => comp ω 1) (fun ω => comp ω 0))
    (Q : BCirc → Str → FDist)
    (hQ : ∀ lam, ∀ fy ∈ (Samp.outDist noO (unary lam)).support,
      ∀ z ∈ (condY (Samp.outDist noO (unary lam)) (decBCd (comp fy 0))).support,
        (Q (decBCd (comp fy 0)) z).IsProb ∧ ∀ x ∈ (Q (decBCd (comp fy 0)) z).support,
          x.length = lin lam ∧ (decBCd (comp fy 0)).eval x = z)
    (hreal : ∃ Z1 X1 : QAlg G, ∀ lam, ∀ fy ∈ (Samp.outDist noO (unary lam)).support,
      Z1.outDist noO (tup [unary lam, comp fy 0]) =
          condY (Samp.outDist noO (unary lam)) (decBCd (comp fy 0)) ∧
        ∀ z ∈ (condY (Samp.outDist noO (unary lam)) (decBCd (comp fy 0))).support,
          X1.outDist noO (tup [unary lam, comp fy 0, z]) = Q (decBCd (comp fy 0)) z) :
    (LWELossy G → ∃ S : CCScheme, S.IsCP G lin lcc ∧ CCSecure G S Samp Q) ∧
    ((∀ lam, ∀ fy ∈ (Samp.outDist noO (unary lam)).support,
        condY (Samp.outDist noO (unary lam)) (decBCd (comp fy 0)) = unifBits (lcc lam)) →
      OWFExists G → ∃ S : CCScheme, S.IsCP G lin lcc ∧ CCSecure G S Samp Q) := by sorry

end DecCosetMoE
