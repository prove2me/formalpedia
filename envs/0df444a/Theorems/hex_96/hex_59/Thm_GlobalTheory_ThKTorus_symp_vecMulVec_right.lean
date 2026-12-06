-- Prove2me | Theorems.hex_96.hex_59.Thm_GlobalTheory_ThKTorus_symp_vecMulVec_right
-- name    : GlobalTheory.ThKTorus.symp_vecMulVec_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:22:12.405023+00:00
-- url     : https://prove2.me/theorems/9659168c-0116-55b2-a43b-a6913adbadf2
-- title:
--   Th KTorus: symp vec Mul Vec right
-- statement:
--   The Th KTorus construction uses the symp vec Mul Vec right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticBasisOfUnitaryFrame.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticBasisOfUnitaryFrame.lean#L101-L114

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_b5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBasisOfUnitaryFrame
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
open GlobalTheory GlobalTheory.ThKTorus
open Module
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.ThKTorus.symp_vecMulVec_right (σ : E →ₐ[F] E) {n d : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (K : Matrix (Fin d) (Fin d) E) (m : Matrix (Fin n) (Fin d) E) (v : Fin n → E) (w : Fin d → E) :
    symp σ (-1) J K m (Matrix.vecMulVec v w) = colTraceBil σ K (fun l => form σ J (fun r => m r l) v) w := by sorry
