-- Prove2me | Theorems.hex_5b.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mu_of_frames
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mu_of_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:40:16.523711+00:00
-- url     : https://prove2.me/theorems/5b53c50d-4100-4731-9ca4-5766ebab15fc
-- title:
--   Trace Integrality: mu of frames
-- statement:
--   The Trace Integrality construction uses the mu of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMuFrames.lean#L40-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMuFrames.lean#L40-L86

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_f8.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMuFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]
variable [IsTotallyComplex K]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mu_of_frames (A : HLat K) (hA : A.Good) {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (F : FrameData A J) :
    (∀ v, 0 < (gramJ A F.e v).det.re) ∧ (Function.support fun p => vAdd (toH p) (F.Γ p).det).Finite ∧
    (Fintype.card J : ℝ) * A.mu = -(infPart (fun v => (gramJ A F.e v).det.re) + finPart fun p => (F.Γ p).det) := by sorry
