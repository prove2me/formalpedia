-- Prove2me | Theorems.hex_b6.hex_b9.Thm_GlobalTheory_VacTransportLeft_vecMulVec_mem_left
-- name    : GlobalTheory.VacTransportLeft.vecMulVec_mem_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:36:37.511051+00:00
-- url     : https://prove2.me/theorems/b6b9081f-c5ed-573c-af33-4eb8bc43d0c9
-- title:
--   Vac Transport Left: vec Mul Vec mem left
-- statement:
--   The Vac Transport Left construction uses the vec Mul Vec mem left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorLatticeStabiliserLeftPreservesVacuum.lean#L43-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorLatticeStabiliserLeftPreservesVacuum.lean#L43-L58

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocal
import Definitions.hex_af.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorLatticeStabiliserLeftPreservesVacuum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.VacTransportLeft
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.VacTransportLeft.vecMulVec_mem_left {n d : ℕ} (X : Spc F E n) (W : Spc F E d) (v : Pl F) {y : Fin d → E} (hy : y ∈ W.L)
    {z : Fin n → AE F E} (hz : z ∈ GlobalTheory.InertSph.latAt X v) :
    Matrix.vecMulVec z (fun i => inclR (F := F) (AF F) (y i)) ∈ latAtV X W v := by sorry
