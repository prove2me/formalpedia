-- Prove2me | Theorems.hex_c3.hex_0c.Thm_GlobalTheory_ThKSmallLin_theta_add_smul
-- name    : GlobalTheory.ThKSmallLin.theta_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:14:41.39375+00:00
-- url     : https://prove2.me/theorems/c30cf4c8-8c69-549c-8588-4bd5792c002c
-- title:
--   Th KSmall Lin: theta add smul
-- statement:
--   The Th KSmall Lin construction uses the theta add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftLinearCombination.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftLinearCombination.lean#L29-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_5c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecayStatement
import Definitions.hex_55.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLinearCombination
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.ThKSmallLin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKSmallLin.theta_add_smul {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {M : Model σ Y W} {ψ : AddChar (AF F) ℂ}
    {χ χ' : Chr F E} {om : Rep σ Y W} (hw : M.IsWeil ψ χ χ' om) {Φ Ψ : (Fin n × Fin d → AF F) → ℂ}
    (hΦ : Φ ∈ schA F _) (hΨ : Ψ ∈ schA F _) (c : ℂ) (g : UA σ Y.J) (h : UA σ W.J) :
    theta om (Φ + c • Ψ) g h = theta om Φ g h + c * theta om Ψ g h := by sorry
