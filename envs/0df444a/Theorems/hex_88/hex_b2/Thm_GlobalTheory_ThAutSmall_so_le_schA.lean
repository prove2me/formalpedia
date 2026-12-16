-- Prove2me | Theorems.hex_88.hex_b2.Thm_GlobalTheory_ThAutSmall_so_le_schA
-- name    : GlobalTheory.ThAutSmall.so_le_schA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:33:11.656126+00:00
-- url     : https://prove2.me/theorems/88b2e40a-0bca-5758-a945-87bd4c86db76
-- title:
--   Th Aut Small: so le sch A
-- statement:
--   The Th Aut Small construction uses the so le sch A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalCompactInvariantDual.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalCompactInvariantDual.lean#L48-L54

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_a0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenSubgroupFixesPolynomialDatumStatement
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelContinuousStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmoothStatement
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelModerateGrowthStatement
import Definitions.hex_52.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelFiniteTypeStatement
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelCenterFiniteStatement
import Definitions.hex_9a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalCompactInvariantDual
import Theorems.hex_3f.hex_83.Thm_GlobalTheory_KDecayProof_so_le_schA
import Theorems.hex_5f.hex_72.Thm_GlobalTheory_ThKContSmall_so_le_schA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThAutSmall
open GlobalTheory.WeilM GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThAutSmall.so_le_schA {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {M : Model σ Y W} {ψ : AddChar (AF F) ℂ} (hM : M.IsGood ψ)
    {v : Pl F} (t : E →ₐ[F] Fv F v) : M.So ψ t ≤ schA F _ := by sorry
