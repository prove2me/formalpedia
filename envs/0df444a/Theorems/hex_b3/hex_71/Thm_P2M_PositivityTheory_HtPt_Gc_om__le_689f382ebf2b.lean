-- Prove2me | Theorems.hex_b3.hex_71.Thm_P2M_PositivityTheory_HtPt_Gc_om__le_689f382ebf2b
-- name    : P2M_PositivityTheory_HtPt_Gc_om__le_689f382ebf2b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:36.324132+00:00
-- url     : https://prove2.me/theorems/b37132eb-643c-5422-a5f1-184d4cdc13e2
-- title:
--   P2 M Positivity Theory Ht Pt Gc om  le 689f382ebf2b: P2 M Positivity Theory Ht Pt Gc om  le 689f382ebf2b
-- statement:
--   The P2 M Positivity Theory Ht Pt Gc om  le 689f382ebf2b construction uses the P2 M Positivity Theory Ht Pt Gc om  le 689f382ebf2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GcChart.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GcChart.lean#L18-L23

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_71.hex_9d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcIncl
import Definitions.hex_de.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcDescend
import Definitions.hex_e1.hex_b0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcBase
import Definitions.hex_ed.hex_ec.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gc
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  (D : HTChart A K c p R N Ω)

theorem P2M_PositivityTheory_HtPt_Gc_om__le_689f382ebf2b : D.om' ≤ D.om := by sorry

alias «PositivityTheory».«HtPt».«Gc».«om'_le» := P2M_PositivityTheory_HtPt_Gc_om__le_689f382ebf2b
