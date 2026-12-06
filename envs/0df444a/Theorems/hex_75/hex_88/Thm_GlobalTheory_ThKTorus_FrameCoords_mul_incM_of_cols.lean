-- Prove2me | Theorems.hex_75.hex_88.Thm_GlobalTheory_ThKTorus_FrameCoords_mul_incM_of_cols
-- name    : GlobalTheory.ThKTorus.FrameCoords.mul_incM_of_cols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:48:53.386556+00:00
-- url     : https://prove2.me/theorems/75889c3a-dac8-5bd3-9b28-3b3161d5bdbd
-- title:
--   Frame Coords: mul inc M of cols
-- statement:
--   The Frame Coords construction uses the mul inc M of cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticBlockBasisOrthogonal.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticBlockBasisOrthogonal.lean#L30-L36

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_d6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBlockBasisOrthogonal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.FrameCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.ThKTorus.FrameCoords.mul_incM_of_cols {n d : ℕ} (A : Matrix (Fin n) (Fin n) (AE F E)) (m : Matrix (Fin n) (Fin d) E)
    (h : ∀ l, A *ᵥ incV F (fun r => m r l) = incV F (fun r => m r l)) : A * incM F m = incM F m := by sorry
