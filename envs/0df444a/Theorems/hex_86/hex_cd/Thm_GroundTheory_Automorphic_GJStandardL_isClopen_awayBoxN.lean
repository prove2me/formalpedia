-- Prove2me | Theorems.hex_86.hex_cd.Thm_GroundTheory_Automorphic_GJStandardL_isClopen_awayBoxN
-- name    : GroundTheory.Automorphic.GJStandardL.isClopen_awayBoxN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:14:49.254897+00:00
-- url     : https://prove2.me/theorems/86cd57ed-093d-5fd3-8d61-c6148af9491c
-- title:
--   GJStandard L: is Clopen away Box N
-- statement:
--   The GJStandard L construction uses the is Clopen away Box N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L27-L39

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.isClopen_awayBoxN (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClopen (awayBoxN (n := n) (K := K) S) := by sorry
