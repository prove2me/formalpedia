-- Prove2me | Theorems.hex_d6.hex_18.Thm_P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_pow__a4df51162b41
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_pow__a4df51162b41
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:28.676607+00:00
-- url     : https://prove2.me/theorems/d618f960-c188-5433-9dab-d12cb2ac90ad
-- title:
--   P2 M Formalism L2 Global Theory Theory Trace Integrality v Add pow  a4df51162b41: P2 M Formalism L2 Global Theory Theory Trace Integrality v Add pow  a4df51162b41
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Trace Integrality v Add pow  a4df51162b41 construction uses the P2 M Formalism L2 Global Theory Theory Trace Integrality v Add pow  a4df51162b41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMuFrames.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMuFrames.lean#L94-L96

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

theorem P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_pow__a4df51162b41 (w : HeightOneSpectrum (𝓞 K)) (x : K) (m : ℕ) : vAdd w (x ^ m) = m * vAdd w x := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«TraceIntegrality».«vAdd_pow'» := P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_pow__a4df51162b41
