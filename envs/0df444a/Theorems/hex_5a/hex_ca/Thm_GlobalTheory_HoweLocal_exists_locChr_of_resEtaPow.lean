-- Prove2me | Theorems.hex_5a.hex_ca.Thm_GlobalTheory_HoweLocal_exists_locChr_of_resEtaPow
-- name    : GlobalTheory.HoweLocal.exists_locChr_of_resEtaPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:46:10.348285+00:00
-- url     : https://prove2.me/theorems/5aca4d1a-cd73-5df6-8e75-97c1616ff802
-- title:
--   Howe Local: exists loc Chr of res Eta Pow
-- statement:
--   The Howe Local construction uses the exists loc Chr of res Eta Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocChrOfResEtaPow.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocChrOfResEtaPow.lean#L45-L50

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_a2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLiftV
import Definitions.hex_a7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLiftEEqZero
import Definitions.hex_20.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalNormsOfLiftUFEq
import Definitions.hex_e0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocChrOfResEtaPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal

theorem GlobalTheory.HoweLocal.exists_locChr_of_resEtaPow : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (m : ℕ) (χ : Chr F E), IsHecke F E χ →
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ m →
      ∀ v : Pl F, IsEmpty (E →ₐ[F] Fv F v) →
        ∃ χv : (Fv F v ⊗[F] E)ˣ →* Circle, Continuous χv ∧ ResEtaPow (R := Fv F v) ⊥ χv m ∧ GlobalTheory.HoweLocal.IsLocChr χ v χv := by sorry
