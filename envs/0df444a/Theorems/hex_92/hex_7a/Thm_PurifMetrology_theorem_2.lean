-- Prove2me | Theorems.hex_92.hex_7a.Thm_PurifMetrology_theorem_2
-- name    : PurifMetrology.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:48.646218+00:00
-- url     : https://prove2.me/theorems/927aef38-4a85-5326-8554-66ce0a865b62
-- title:
--   Theorem 2 — random purification channels plus individual measurements attain the HCRB (18) and twice the QCRB (19) asymptotically
-- statement:
--   Assume Appendix A (1)–(9). (18) For every real cost matrix W ≻ 0 there is a measurement protocol — a random purification channel Φ^{d,r}_n acting collectively on the n copies ρ_θ^{⊗n} (any channel with the specification of Eq. (20)), followed by individual measurements on the copies (Stage 1 on n₁(n) copies, Stage 2 on the others chosen from the Stage-1 outcomes, finitely many outcomes) and an estimator θ̂(n) ∈ ℝ^m — such that θ̂(n) is asymptotically unbiased (∀θ ∈ Θ, lim_n E_θ[θ̂(n)] = θ) and, for every θ ∈ Θ, lim_{n→∞} n Tr(W V(θ̂(n))) = C_H(ρ_θ, W), V the MSEM at θ. (19) There is another protocol of the same kind (different individual measurements), not depending on W, whose estimator is asymptotically unbiased and satisfies lim_{n→∞} n V(θ̂(n)) = 2 J(ρ_θ)⁻¹ for every θ ∈ Θ. In both parts the protocol is chosen before the unknown θ.
--
--   Differences from the source:
--   - generalization: "a measurement protocol using random purification channels … and subsequent individual measurements" → ∃ P : TwoStageProtocol (Stage-1 single-copy POVMs on n₁(n) copies, Stage-2 single-copy POVMs chosen from the Stage-1 outcomes, finite outcome sets); reason: the class is the paper's own End-Matter protocol and is contained in "RPC + subsequent individual measurements", so the existence claim over it implies the printed one
--   - encoding: Φ^{d,r}_n of Eq. (20) (Haar average of n copies of a randomized purification) → every channel family R n with the published specification IsRPC d r n (R n); the conclusions hold for each such R; reason: IsRPC is Eq. (20); it fixes R(ρθ^{⊗n}) since rank ρθ = r, and such channels exist (MixedCloning.Optimal.rpc_exists, 1 ≤ r ≤ d)
--   - reading: an estimator maps outcomes "to Θ" (Preliminaries) → θ̂(n) takes values in ℝ^m; reason: the paper's Theorem 2 estimator is the average of per-copy locally unbiased estimates (D5)/(D16), which lie in ℝ^m
--   - reading: "∀θ ∈ Θ, lim_{n→∞} …" for "a measurement protocol" → ∃ protocol before ∀ θ ∈ Θ (it may depend on W in (18), never on θ); (19)'s protocol does not depend on W; reason: the protocol cannot know the unknown parameter; the End Matter builds it from W, d, r and the model only
--   - reading: C_H(ρ, W) := min_X … (Eq. (5)) → hcrb := sInf of the objective values over the X satisfying Eq. (4); reason: attainment is not part of the statement; the value set is bounded below by 0 for W ⪰ 0 and nonempty under (6) (and, for ψ, by Appendix B), so the infimum is the paper's min whenever it is attained
--   - reading: (9): ρθ "along with all regularity assumptions (except (1))" extends from Θ to Θ⋄ ⊇ Θ̄; (7), (8) uniform constants → AppendixA_Thm2: Θ open bounded; Θd open bounded with closure Θ ⊆ Θd; (2)–(6) and the uniform bounds (7) c ≤ λ_i and (8) a•1 ⪯ J(ρθ) ⪯ b•1 (a, b, c > 0) on Θd; reason: (9) says every regularity assumption except (1), so also (7) and (8), holds on Θ⋄; this is what makes the statements on Θ̄ meaningful
--   - encoding: QFIM J (SLD), Eq. (F2) for ρθ and (C19) for pure states → qfim: Eq. (F2) over Mathlib's eigenbasis of ρ x, sum over λ_k + λ_{k′} > 0, for every density-matrix family; the pure family is ϕ ↦ |ψ_ϕ⟩⟨ψ_ϕ|, where (F2) equals (C19); reason: (F2) is basis independent and is the paper's formula; one definition covers the mixed and the pure families
--   - reading: ρθ ∈ ℝ^{d×d} (Appendix A (2)) → complex d×d density matrices ρ θ : Matrix (Fin d) (Fin d) ℂ with unit trace; reason: the paper treats ρθ as a quantum state with Hermitian (complex) operators throughout (Eqs. (4), (11)); the real case is included
--   - encoding: Appendix A (2) ρθ is C³ and (3) ρθ has rank r with distinct positive eigenvalues, (4) the C³ eigen-decomposition → SpectralOn: orthonormal e_i, ρ θ = Σ_i λ_i |e_i⟩⟨e_i|, λ_i > 0 for the r support indices (indices from 0: i < r), λ_i = 0 otherwise, distinct positive λ_i, λ_i and e_i C³ on the set; r ≤ d as a binder; reason: (2), the rank and positivity of (3) follow from (4) with C³ data and are not repeated; r ≤ d is implied by rank r and only types the support indices
-- source:
--   arXiv:2605.03975v3, Theorem 2, p. 4

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_15.hex_ee.Def_PurifMetrology_hcrb
import Definitions.hex_07.hex_6e.Def_PurifMetrology_asymUnbiased
import Definitions.hex_f7.hex_71.Def_PurifMetrology_Protocol

namespace PurifMetrology

open Matrix MixedCloning.Optimal Filter Topology

/-- **Theorem 2** (arXiv:2605.03975v3, p. 4).  Under Appendix A (1)–(9):
(18) for every cost matrix `W ≻ 0` there is a protocol — a random purification channel
`Φ^{d,r}_n` (any channel with the specification `IsRPC d r n`, Eq. (20)) on `ρ_θ^{⊗n}`, then
individual measurements on the copies (two stages, the second chosen from the outcomes of the
first) — whose estimator `θ̂(n)` is asymptotically unbiased and satisfies
`lim_{n→∞} n Tr(W V(θ̂(n))) = C_H(ρ_θ, W)` for every `θ ∈ Θ`;
(19) switching the individual measurements gives an asymptotically unbiased estimator with
`lim_{n→∞} n V(θ̂(n)) = 2 J(ρ_θ)⁻¹` for every `θ ∈ Θ`.
The protocol is chosen before `θ`. -/
theorem theorem_2 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e) :
    (∀ W : Matrix (Fin m) (Fin m) ℝ, W.PosDef →
      ∃ P : TwoStageProtocol m d r,
        ∀ R : (n : ℕ) → QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n),
          (∀ n, IsRPC d r n (R n)) →
            AsymptoticallyUnbiased Θ (fun n θ => P.mean n (R n) (ρ θ)) ∧
            ∀ θ ∈ Θ, Tendsto (fun n : ℕ => (n : ℝ) * (W * P.mse n (R n) (ρ θ) θ).trace)
              atTop (𝓝 (hcrb ρ θ W))) ∧
    (∃ P : TwoStageProtocol m d r,
      ∀ R : (n : ℕ) → QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n),
        (∀ n, IsRPC d r n (R n)) →
          AsymptoticallyUnbiased Θ (fun n θ => P.mean n (R n) (ρ θ)) ∧
          ∀ θ ∈ Θ, Tendsto (fun n : ℕ => (n : ℝ) • P.mse n (R n) (ρ θ) θ)
            atTop (𝓝 ((2 : ℝ) • (qfim ρ θ)⁻¹))) := by sorry

end PurifMetrology
