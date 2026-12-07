-- Prove2me | Theorems.hex_49.hex_e4.Thm_GlobalTheory_HoweLocal_locChr_exists
-- name    : GlobalTheory.HoweLocal.locChr_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:45:46.346008+00:00
-- url     : https://prove2.me/theorems/49e49516-63b5-5629-9f69-98065c104d03
-- title:
--   Howe Local: loc Chr exists
-- statement:
--   The Howe Local construction uses the loc Chr exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocChrOfResEtaPow.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocChrOfResEtaPow.lean#L17-L43

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_a2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLiftV
import Definitions.hex_a7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLiftEEqZero
import Definitions.hex_20.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalNormsOfLiftUFEq
import Definitions.hex_e0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocChrOfResEtaPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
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

theorem GlobalTheory.HoweLocal.locChr_exists (hC : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F), Continuous (GlobalTheory.HoweLocal.liftU (F := F) (E := E) v)) (hN : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (z : (Fv F v ⊗[F] E)ˣ), Units.map (Algebra.norm (AF F) : AE F E →* AF F) (GlobalTheory.HoweLocal.liftU v z) = GlobalTheory.HoweLocal.liftUF v (Units.map (Algebra.norm (Fv F v) : Fv F v ⊗[F] E →* Fv F v) z)) (hQ : GlobalTheory.Published.QuadraticClassFieldTheory → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Module.finrank F E = 2 → ∀ (v : Pl F) (a : (Fv F v)ˣ) (t : Fˣ) (z : (AE F E)ˣ), GlobalTheory.HoweLocal.liftUF v a = Units.map (algebraMap F (AF F)).toMonoidHom t * Units.map (Algebra.norm (AF F) : AE F E →* AF F) z → a ∈ (Units.map (Algebra.norm (Fv F v) : Fv F v ⊗[F] E →* Fv F v)).range) : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (m : ℕ) (χ : Chr F E), IsHecke F E χ →
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χ m →
      ∀ v : Pl F, IsEmpty (E →ₐ[F] Fv F v) →
        ∃ χv : (Fv F v ⊗[F] E)ˣ →* Circle, Continuous χv ∧ ResEtaPow (R := Fv F v) ⊥ χv m ∧ GlobalTheory.HoweLocal.IsLocChr χ v χv := by sorry
