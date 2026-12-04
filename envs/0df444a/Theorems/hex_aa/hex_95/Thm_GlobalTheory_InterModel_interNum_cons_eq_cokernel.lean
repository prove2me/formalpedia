-- Prove2me | Theorems.hex_aa.hex_95.Thm_GlobalTheory_InterModel_interNum_cons_eq_cokernel
-- name    : GlobalTheory.InterModel.interNum_cons_eq_cokernel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:32:22.889844+00:00
-- url     : https://prove2.me/theorems/aa95c2fc-cc9d-5301-922b-a7f3c828101a
-- title:
--   Inter Model: inter Num cons eq cokernel
-- statement:
--   The Inter Model construction uses the inter Num cons eq cokernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/InterNumConsEqCokernel.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/InterNumConsEqCokernel.lean#L18-L23

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]

theorem GlobalTheory.InterModel.interNum_cons_eq_cokernel (F : X.Modules) {M : LB X} (hM : M.IsLB) (σ : LB.Sec M)
    [Mono (cut F hM σ)] (hF : FiniteCohTwists k F) {d : ℕ} {P : Fin d → LB X}
    (hP : ∀ i, (P i).IsLB) :
    interNum k F (Fin.cons M P : Fin (d + 1) → LB X) = interNum k (cokernel (cut F hM σ)) P := by sorry
