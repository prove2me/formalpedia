-- Prove2me | Theorems.hex_51.hex_73.Thm_GroundTheory_Automorphic_GJStandardL_summable_residueCard_inv_sq
-- name    : GroundTheory.Automorphic.GJStandardL.summable_residueCard_inv_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:32.244764+00:00
-- url     : https://prove2.me/theorems/51736f88-4a71-5361-aa5d-9ca202d67243
-- title:
--   GJStandard L: summable residue Card inv sq
-- statement:
--   The GJStandard L construction uses the summable residue Card inv sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardL.lean#L332-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardL.lean#L332-L340

import Mathlib
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardL.summable_residueCard_inv_sq (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Summable fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
      ((LocalField.residueCard ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) : ℝ) ^ (2 : ℝ))⁻¹ := by sorry
