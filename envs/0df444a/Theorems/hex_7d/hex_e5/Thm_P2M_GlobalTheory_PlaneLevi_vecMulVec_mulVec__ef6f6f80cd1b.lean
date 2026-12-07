-- Prove2me | Theorems.hex_7d.hex_e5.Thm_P2M_GlobalTheory_PlaneLevi_vecMulVec_mulVec__ef6f6f80cd1b
-- name    : P2M_GlobalTheory_PlaneLevi_vecMulVec_mulVec__ef6f6f80cd1b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:31:41.978564+00:00
-- url     : https://prove2.me/theorems/7de52933-83c0-515e-adf5-fd39b7994718
-- title:
--   P2 M Global Theory Plane Levi vec Mul Vec mul Vec  ef6f6f80cd1b: P2 M Global Theory Plane Levi vec Mul Vec mul Vec  ef6f6f80cd1b
-- statement:
--   The P2 M Global Theory Plane Levi vec Mul Vec mul Vec  ef6f6f80cd1b construction uses the P2 M Global Theory Plane Levi vec Mul Vec mul Vec  ef6f6f80cd1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryScalingVector.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryScalingVector.lean#L46-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLevi
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem P2M_GlobalTheory_PlaneLevi_vecMulVec_mulVec__ef6f6f80cd1b (x w v : Fin n → E) : Matrix.vecMulVec x w *ᵥ v = (w ⬝ᵥ v) • x := by sorry

alias «GlobalTheory».«PlaneLevi».«vecMulVec_mulVec'» := P2M_GlobalTheory_PlaneLevi_vecMulVec_mulVec__ef6f6f80cd1b
