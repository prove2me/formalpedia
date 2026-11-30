-- Prove2me | Theorems.hex_d5.hex_a3.Thm_PositivityTheory_Xgn_TestGroupPoint_pt_tate
-- name    : PositivityTheory.Xgn.TestGroupPoint.pt_tate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:58:48.491232+00:00
-- url     : https://prove2.me/theorems/d5a3b69a-75e5-56cd-8a0b-617c935b0fab
-- title:
--   Test Group Point: pt tate
-- statement:
--   The Test Group Point construction uses the pt tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ChartMatrices.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ChartMatrices.lean#L25-L27

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_5e.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsFractionRingOfIntegers
import Definitions.hex_74.hex_4c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FreeOfFg
import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart
import Definitions.hex_95.hex_d5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ChartMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω' : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']

theorem PositivityTheory.Xgn.TestGroupPoint.pt_tate (P : HTPoint C O c κ N V Ω') (m : Ix E N) :
    P.tate (dl m) = P.ρ (RingOfIntegers.basis E m.2) (P.t m.1) := by sorry
