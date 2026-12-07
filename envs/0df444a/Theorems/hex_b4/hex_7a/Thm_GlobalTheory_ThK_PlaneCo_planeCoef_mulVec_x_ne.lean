-- Prove2me | Theorems.hex_b4.hex_7a.Thm_GlobalTheory_ThK_PlaneCo_planeCoef_mulVec_x_ne
-- name    : GlobalTheory.ThK.PlaneCo.planeCoef_mulVec_x_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:15:45.055776+00:00
-- url     : https://prove2.me/theorems/b47a06da-00b4-51c0-90a6-84a72fedaaee
-- title:
--   Plane Co: plane Coef mul Vec x ne
-- statement:
--   The Plane Co construction uses the plane Coef mul Vec x ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRingEmbeddingRows.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRingEmbeddingRows.lean#L29-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRingEmbeddingRows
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.PlaneCo.planeCoef_mulVec_x_ne {n n₁ : ℕ} (H : Plane E n n₁) {k : Fin n₁ ⊕ Fin 2} (hk : k ≠ .inr 0) :
    (planeCoef H *ᵥ H.x) k = 0 := by sorry
