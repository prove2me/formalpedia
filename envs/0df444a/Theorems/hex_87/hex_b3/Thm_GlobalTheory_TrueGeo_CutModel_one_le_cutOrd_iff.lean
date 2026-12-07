-- Prove2me | Theorems.hex_87.hex_b3.Thm_GlobalTheory_TrueGeo_CutModel_one_le_cutOrd_iff
-- name    : GlobalTheory.TrueGeo.CutModel.one_le_cutOrd_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:42:02.554747+00:00
-- url     : https://prove2.me/theorems/87b3dd6b-7883-5581-a981-06f887e8ec16
-- title:
--   Cut Model: one le cut Ord iff
-- statement:
--   The Cut Model construction uses the one le cut Ord iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L314-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L314-L326

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
variable (F) (N : ℕ)

theorem GlobalTheory.TrueGeo.CutModel.one_le_cutOrd_iff (j : Fin (N + 1)) :
    1 ≤ cutOrd (proj F N) E (crd F N) (unitCoef E N) (projHyp F N) (crd F N j) ↔ j ≠ 0 := by sorry
