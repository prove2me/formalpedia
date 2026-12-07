-- Prove2me | Theorems.hex_82.hex_76.Thm_GlobalTheory_TrueGeo_CutModel_cutGood_empty
-- name    : GlobalTheory.TrueGeo.CutModel.cutGood_empty
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:41:32.787156+00:00
-- url     : https://prove2.me/theorems/827602dd-f7a3-5c0a-a9eb-c4d6cb1bbe1a
-- title:
--   Cut Model: cut Good empty
-- statement:
--   The Cut Model construction uses the cut Good empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L421-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L421-L432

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
omit [NumberField F] [NumberField E]

theorem GlobalTheory.TrueGeo.CutModel.cutGood_empty (hd : 1 ≤ Y.dim) (bd : Y.Cl) (Δ : Y.Dv) (f : Y.Fn) :
    cutSet Y E ![1] (fun _ _ => 1) = ∅ ∧ cutGood Y E ![1] (fun _ _ => 1) bd ∧
      cutOrd Y E ![1] (fun _ _ => 1) Δ f = 0 := by sorry
