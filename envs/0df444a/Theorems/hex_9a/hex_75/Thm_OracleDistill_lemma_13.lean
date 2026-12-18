-- Prove2me | Theorems.hex_9a.hex_75.Thm_OracleDistill_lemma_13
-- name    : OracleDistill.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:21.013629+00:00
-- url     : https://prove2.me/theorems/9a75ac4d-46be-59f3-b035-5a3184ab5424
-- title:
--   Lemma 13 — distillation error ≤ 2 max ϵagg + recovery error
-- statement:
--   (Error of the distilled oracle; arXiv:2609.31596v1, Lemma 13, p. 41). For all response error patterns `τ` and `σ`, every channel `E^tot_f` on the query-block index registers, and every recovery channel `Rec_I`, the general distilled oracle (B26) satisfies `‖Ô^{τ,σ}_f[E^tot_f, Rec_I] − O_f‖⋄ ≤ 2 max_{x,y} ϵ_agg(x, y; f, τ) + ‖Rec_I ∘ E^tot_f ∘ Enc_I − I_DI‖⋄` (B42). The seed is a unit vector; the threshold `w*` is arbitrary.
--
--   Differences from the source:
--   - generalization: every recovery channel Rec_I for which the general distilled oracle (B26) is defined (those satisfying (B22)) → every channel Rec_I : QI ⊗ DI → DI; reason: the proof uses only that Rec_I is a channel (data processing); it specializes to the recoveries of (B26)
--   - encoding: max_{x,y} ϵ_agg → ⨆ x, ⨆ y (a maximum over a finite nonempty set); reason: same value
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 13, p. 41

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 13** (Error of the distilled oracle; arXiv:2609.31596v1, Lemma 13, p. 41). For all response
error patterns `τ` and `σ`, every channel `E^tot_f` on the query-block index registers, and every
recovery channel `Rec_I`, the general distilled oracle (B26) satisfies
`‖Ô^{τ,σ}_f[E^tot_f, Rec_I] − O_f‖⋄ ≤ 2 max_{x,y} ϵ_agg(x, y; f, τ) + ‖Rec_I ∘ E^tot_f ∘ Enc_I − I_DI‖⋄`
(B42). The seed is a unit vector; the threshold `w*` is arbitrary. -/
theorem lemma_13 {n m : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (L : ℕ) (w : ℝ)
    (Etot : Superop (QI n L) (QI n L)) (hE : IsChannel Etot)
    (Rec : Superop (QI n L × Bits n) (Bits n)) (hRec : IsChannel Rec)
    (τ σ : Fin L → Bits m) (f : Bits n → Bits m) :
    dnorm (genDistilled Θs L w Etot Rec τ σ f - boolOracle f) ≤
      2 * (⨆ x : Bits n, ⨆ y : Bits m, epsAgg Θs L w f x y τ) +
        dnorm (Rec ∘ₗ tensorMap Etot (idS (Bits n)) ∘ₗ encI Θs L - idS (Bits n)) := by sorry

end OracleDistill
