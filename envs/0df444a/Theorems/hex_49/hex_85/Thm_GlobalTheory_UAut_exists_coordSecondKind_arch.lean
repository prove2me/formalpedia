-- Prove2me | Theorems.hex_49.hex_85.Thm_GlobalTheory_UAut_exists_coordSecondKind_arch
-- name    : GlobalTheory.UAut.exists_coordSecondKind_arch
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T21:06:42.029493+00:00
-- url     : https://prove2.me/theorems/4985d6e8-2ca3-5308-b703-286eedfacbda
-- title:
--   UAut: exists coord Second Kind arch
-- statement:
--   The UAut construction uses the exists coord Second Kind arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecondKindCoordinatesUnitaryArchimedeanPla.lean#L9-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecondKindCoordinatesUnitaryArchimedeanPla.lean#L9-L56

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroupStatement
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecondKindCoordinatesUnitaryArchimedeanPla
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut Filter Topology
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.UAut

theorem GlobalTheory.UAut.exists_coordSecondKind_arch : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ w : InfinitePlace F, ∃ (d : ℕ) (η : Fin d → ℝ → GAd σ J) (s : GArch σ J w → Fin d → ℝ),
      (∀ i, IsRealLine σ J (η i)) ∧ Tendsto s (𝓝 1) (𝓝 0) ∧
        ∀ᶠ y in 𝓝 1, embArch σ J w y = (List.ofFn fun i => η i (s y i)).prod := by sorry
