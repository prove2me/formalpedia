-- Prove2me | Theorems.hex_b4.hex_52.Thm_PositivityTheory_TfC_OccursIff_Trace_orbit_isLocallyConstant
-- name    : PositivityTheory.TfC.OccursIff.Trace.orbit_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:21:03.287201+00:00
-- url     : https://prove2.me/theorems/b452ed64-3347-42aa-8045-79c74ffb8161
-- title:
--   Trace: orbit is Locally Constant
-- statement:
--   The Trace construction uses the orbit is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccTrace.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/OccTrace.lean#L15-L26

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_8a.hex_bc.Def_Development_WeilBound_CuspidalAdmissibility_OccTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.OccursIff PositivityTheory.TfC.OccursIff.Trace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {X : Type} [AddCommGroup X] [Module ℂ X]
omit [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

theorem PositivityTheory.TfC.OccursIff.Trace.orbit_isLocallyConstant (ρ : Representation ℂ G X) (hρ : IsSmooth ρ) (v : X) :
    IsLocallyConstant fun g => ρ g v := by sorry
