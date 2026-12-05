-- Prove2me | Theorems.hex_8a.hex_e1.Thm_GroundTheory_Automorphic_GJStandardL_continuous_entriesAt
-- name    : GroundTheory.Automorphic.GJStandardL.continuous_entriesAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:16:36.774284+00:00
-- url     : https://prove2.me/theorems/8ae1b06f-4e98-52c8-88dd-fe67f73799ac
-- title:
--   GJStandard L: continuous entries At
-- statement:
--   The GJStandard L construction uses the continuous entries At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L21-L22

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

theorem GroundTheory.Automorphic.GJStandardL.continuous_entriesAt (v : HeightOneSpectrum (𝓞 K)) : Continuous (entriesAt (n := n) v) := by sorry
