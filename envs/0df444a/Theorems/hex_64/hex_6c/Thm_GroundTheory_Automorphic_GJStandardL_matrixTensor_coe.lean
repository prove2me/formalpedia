-- Prove2me | Theorems.hex_64.hex_6c.Thm_GroundTheory_Automorphic_GJStandardL_matrixTensor_coe
-- name    : GroundTheory.Automorphic.GJStandardL.matrixTensor_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:15:31.128915+00:00
-- url     : https://prove2.me/theorems/646c5b7f-def0-572f-b2c7-e86257c927a8
-- title:
--   GJStandard L: matrix Tensor coe
-- statement:
--   The GJStandard L construction uses the matrix Tensor coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L182-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLTensor.lean#L182-L189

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

theorem GroundTheory.Automorphic.GJStandardL.matrixTensor_coe (φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ)
    (g : AdelicGLn.AdelicGL K n) :
    matrixTensor φ Φ (g : Matrix (Fin n) (Fin n) 𝔸[K]) =
      archSchwartz φ (archComp K n g : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) *
        ∏ᶠ v, Φ v (localComp n v g : Matrix (Fin n) (Fin n) (v.adicCompletion K)) := by sorry
