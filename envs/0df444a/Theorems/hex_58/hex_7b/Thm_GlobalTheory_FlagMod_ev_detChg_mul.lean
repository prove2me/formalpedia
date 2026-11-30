-- Prove2me | Theorems.hex_58.hex_7b.Thm_GlobalTheory_FlagMod_ev_detChg_mul
-- name    : GlobalTheory.FlagMod.ev_detChg_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:21:37.989178+00:00
-- url     : https://prove2.me/theorems/587be14e-79b1-4b4f-9abc-bf9a9436a507
-- title:
--   Flag Mod: ev det Chg mul
-- statement:
--   The Flag Mod construction uses the ev det Chg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsChartOfIsLocalRing.lean#L354-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsChartOfIsLocalRing.lean#L354-L359

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteMchartCover
import Definitions.hex_31.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NonemptyLift
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
variable {S : Type} [CommRing S]

theorem GlobalTheory.FlagMod.ev_detChg_mul (M M' M'' : MChart Y) (x : Sp S ⟶ Y.X) (h₁ : ⊤ ≤ x ⁻¹ᵁ (M.U ⊓ M'.U))
    (h₂ : ⊤ ≤ x ⁻¹ᵁ (M'.U ⊓ M''.U)) (h₃ : ⊤ ≤ x ⁻¹ᵁ (M.U ⊓ M''.U)) :
    ev x _ h₁ (detChg M M').val * ev x _ h₂ (detChg M' M'').val = ev x _ h₃ (detChg M M'').val := by sorry
