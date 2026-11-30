-- Prove2me | Theorems.hex_5c.hex_a2.Thm_P2M_PositivityTheory_HtPt_Gc_h_mem_om__b8b5bdb9e5b7
-- name    : P2M_PositivityTheory_HtPt_Gc_h_mem_om__b8b5bdb9e5b7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:47:34.675653+00:00
-- url     : https://prove2.me/theorems/5ca222e8-13bf-4d77-8a01-afd59fba284e
-- title:
--   P2 M Positivity Theory Ht Pt Gc h mem om  b8b5bdb9e5b7: P2 M Positivity Theory Ht Pt Gc h mem om  b8b5bdb9e5b7
-- statement:
--   The P2 M Positivity Theory Ht Pt Gc h mem om  b8b5bdb9e5b7 construction uses the P2 M Positivity Theory Ht Pt Gc h mem om  b8b5bdb9e5b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GcChart.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GcChart.lean#L28-L29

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

theorem P2M_PositivityTheory_HtPt_Gc_h_mem_om__b8b5bdb9e5b7 (x : Fin N → 𝓞 E) : D.h x ∈ D.om' := by sorry

alias «PositivityTheory».«HtPt».«Gc».«h_mem_om'» := P2M_PositivityTheory_HtPt_Gc_h_mem_om__b8b5bdb9e5b7
