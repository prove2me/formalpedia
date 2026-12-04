-- Prove2me | Theorems.hex_81.hex_56.Thm_P2M_PositivityTheory_jumpWindows_CornerGLContinuity_continuous_cornerGL__2aa479c81cb2
-- name    : P2M_PositivityTheory_jumpWindows_CornerGLContinuity_continuous_cornerGL__2aa479c81cb2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:53:02.400275+00:00
-- url     : https://prove2.me/theorems/81568192-c209-5d60-961e-84355795f29e
-- title:
--   P2 M Positivity Theory jump Windows Corner GLContinuity continuous corner GL  2aa479c81cb2: P2 M Positivity Theory jump Windows Corner GLContinuity continuous corner GL  2aa479c81cb2
-- statement:
--   The P2 M Positivity Theory jump Windows Corner GLContinuity continuous corner GL  2aa479c81cb2 construction uses the P2 M Positivity Theory jump Windows Corner GLContinuity continuous corner GL  2aa479c81cb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/CornerGLContinuity.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/CornerGLContinuity.lean#L67-L73

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_87.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CornerGLContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.CornerGLContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem P2M_PositivityTheory_jumpWindows_CornerGLContinuity_continuous_cornerGL__2aa479c81cb2 {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
    [IsTopologicalRing R] [IsTopologicalRing S] (s : R →ₙ+* S) (hs : Continuous s) :
    Continuous (cornerGL a s) := by sorry

alias «PositivityTheory».«jumpWindows».«CornerGLContinuity».«continuous_cornerGL'» := P2M_PositivityTheory_jumpWindows_CornerGLContinuity_continuous_cornerGL__2aa479c81cb2
