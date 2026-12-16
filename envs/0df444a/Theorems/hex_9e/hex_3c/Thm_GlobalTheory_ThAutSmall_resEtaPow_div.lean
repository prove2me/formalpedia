-- Prove2me | Theorems.hex_9e.hex_3c.Thm_GlobalTheory_ThAutSmall_resEtaPow_div
-- name    : GlobalTheory.ThAutSmall.resEtaPow_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:25:44.333558+00:00
-- url     : https://prove2.me/theorems/9e3c8628-8b9b-57d3-8636-2032bbbed92a
-- title:
--   Th Aut Small: res Eta Pow div
-- statement:
--   The Th Aut Small construction uses the res Eta Pow div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalCompactInvariantDual.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalCompactInvariantDual.lean#L29-L40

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
import Theorems.hex_bb.hex_d0.Thm_GlobalTheory_KDecayProof_resEtaPow_div
import Theorems.hex_9a.hex_41.Thm_GlobalTheory_ThKContSmall_resEtaPow_div
import Theorems.hex_e9.hex_ec.Thm_GlobalTheory_ThKRatInv_resEtaPow_div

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

theorem GlobalTheory.ThAutSmall.resEtaPow_div {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {K : Subgroup Rˣ}
    {χ χ' : Aˣ →* Circle} {n m k : ℕ} (h : ResEtaPow K χ n) (h' : ResEtaPow K χ' m) (hk : k = n + m) :
    ResEtaPow K (χ / χ') k := by sorry
