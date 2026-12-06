-- Prove2me | Theorems.hex_5c.hex_d6.Thm_GlobalTheory_TwoPlaneWitt_form_mulVec
-- name    : GlobalTheory.TwoPlaneWitt.form_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:04.421999+00:00
-- url     : https://prove2.me/theorems/5cd66d1b-c2b2-533c-8291-a7d37ae17cd0
-- title:
--   Two Plane Witt: form mul Vec
-- statement:
--   The Two Plane Witt construction uses the form mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsWittFrameExtend.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsWittFrameExtend.lean#L33-L37

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_00.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCentreLawZero
import Definitions.hex_08.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwoPlaneFrame
import Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerRestrictsToOrthocomp
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_9a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsWittFrameExtend
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.PlaneTwo GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.TwoPlaneWitt
open Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem GlobalTheory.TwoPlaneWitt.form_mulVec {σ : E →ₐ[F] E} {n m : ℕ} (J : Matrix (Fin n) (Fin n) E) (ι : Matrix (Fin n) (Fin m) E)
    (u v : Fin m → E) : form σ J (ι *ᵥ u) (ι *ᵥ v) = form σ (ιᵀ * J * ι.map σ) u v := by sorry
