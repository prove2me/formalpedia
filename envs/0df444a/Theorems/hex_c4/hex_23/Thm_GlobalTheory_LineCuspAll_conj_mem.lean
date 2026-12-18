-- Prove2me | Theorems.hex_c4.hex_23.Thm_GlobalTheory_LineCuspAll_conj_mem
-- name    : GlobalTheory.LineCuspAll.conj_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T05:00:13.85491+00:00
-- url     : https://prove2.me/theorems/c423a69a-7b82-582c-a163-84b60562b89f
-- title:
--   Line Cusp All: conj mem
-- statement:
--   The Line Cusp All construction uses the conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstTermZeroAllLines.lean#L177-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstTermZeroAllLines.lean#L177-L207

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormYXNeZero
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_d6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstTermZeroAllLines
import Theorems.hex_69.hex_5a.Thm_GlobalTheory_CTLevi_conj_mem
import Theorems.hex_bc.hex_b9.Thm_GlobalTheory_GardingVec_conj_mem
import Theorems.hex_af.hex_78.Thm_GlobalTheory_HkB_LocSplit_conj_mem
import Theorems.hex_7e.hex_d7.Thm_GlobalTheory_HolDict_ModelRep_conj_mem
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_LFun_InertChart_conj_mem
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_f6.hex_f6.Thm_GlobalTheory_PolarSB_conj_mem
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
import Theorems.hex_f6.hex_c4.Thm_GlobalTheory_RootEx_Radical_conj_mem
import Theorems.hex_60.hex_f6.Thm_GlobalTheory_TrueChars_conj_mem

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.ThKLiftCusp GlobalTheory.ThKOrthVInt
noncomputable section
open GlobalTheory GlobalTheory.LineCuspAll
open GlobalTheory.ThKLineCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.LineCuspAll.conj_mem {n : ℕ} (W : Spc F E n) (γ : UA σ W.J) {x y : Fin n → E} (hγ : mat γ *ᵥ incV F x = incV F y)
    {u : UA σ W.J} (hu : u ∈ unipSp σ W (Matrix.of fun i (_ : Fin 1) => x i)) :
    γ * u * γ⁻¹ ∈ unipSp σ W (Matrix.of fun i (_ : Fin 1) => y i) := by sorry
