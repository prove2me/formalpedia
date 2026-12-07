-- Prove2me | Theorems.hex_53.hex_6a.Thm_GlobalTheory_ThK_PlaneCo_LatDec_planeCoef_mulVec_smul_x_eq_zero_of_ne
-- name    : GlobalTheory.ThK.PlaneCo.LatDec.planeCoef_mulVec_smul_x_eq_zero_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:29:59.357123+00:00
-- url     : https://prove2.me/theorems/536a80a1-c0e1-5f9b-9249-26d7104dfff5
-- title:
--   Lat Dec: plane Coef mul Vec smul x eq zero of ne
-- statement:
--   The Lat Dec construction uses the plane Coef mul Vec smul x eq zero of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInvariantPlaneTransform.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInvariantPlaneTransform.lean#L26-L28

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRestriction
import Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRingEmbeddingRows
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantPlaneTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.LatDec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.PlaneCo.LatDec.planeCoef_mulVec_smul_x_eq_zero_of_ne {n n₁ : ℕ} (H : Plane E n n₁) (s : E) {k : Fin n₁ ⊕ Fin 2} (hk : k ≠ .inr 0) :
    (planeCoef H *ᵥ (s • H.x)) k = 0 := by sorry
