-- Prove2me | Theorems.hex_af.hex_26.Thm_GlobalTheory_ScalarExtEig_span_image_ker
-- name    : GlobalTheory.ScalarExtEig.span_image_ker
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:49:49.572021+00:00
-- url     : https://prove2.me/theorems/af2673be-484d-5fb6-ba45-06cf8d8ff2f3
-- title:
--   Scalar Ext Eig: span image ker
-- statement:
--   The Scalar Ext Eig construction uses the span image ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanImageMaxGenEigenspace.lean#L154-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanImageMaxGenEigenspace.lean#L154-L174

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open GlobalTheory GlobalTheory.ScalarExtEig
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  {σ : K →+* ℂ} (j : V →ₛₗ[σ] W)
variable {ι : Type} [Finite ι] (b : Module.Basis ι K V)

theorem GlobalTheory.ScalarExtEig.span_image_ker (hli : LinearIndependent ℂ (fun k => j (b k)))
    (hsp : Submodule.span ℂ (Set.range fun k => j (b k)) = ⊤) (f : Module.End K V)
    (fC : Module.End ℂ W) (hf : ∀ v, j (f v) = fC (j v)) :
    Submodule.span ℂ (j '' (LinearMap.ker f : Set V)) = LinearMap.ker fC := by sorry
