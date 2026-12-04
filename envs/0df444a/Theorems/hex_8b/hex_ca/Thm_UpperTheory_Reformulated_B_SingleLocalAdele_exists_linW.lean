-- Prove2me | Theorems.hex_8b.hex_ca.Thm_UpperTheory_Reformulated_B_SingleLocalAdele_exists_linW
-- name    : UpperTheory.Reformulated.B.SingleLocalAdele.exists_linW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:24.050822+00:00
-- url     : https://prove2.me/theorems/8bca09f5-2314-55d7-aee1-a7fc3d7745d4
-- title:
--   Single Local Adele: exists lin W
-- statement:
--   The Single Local Adele construction uses the exists lin W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SingleLocalAdele.lean#L458-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SingleLocalAdele.lean#L458-L469

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_c7.hex_34.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FourierTransformBijective
import Definitions.hex_2b.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SymmetricShiftIsUnit
import Definitions.hex_0f.hex_1a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardAdditiveCharacter
import Definitions.hex_a3.hex_18.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzFunctionGeneration
import Definitions.hex_fc.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SingleLocalAdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.SingleLocalAdele.exists_linW :
    ∀ {F E : Type} [inst : Field F] [inst_1 : NumberField F] [inst_2 : Field E] [inst_3 : NumberField E]
      [inst_4 : Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n} {W : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E d}
      (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (M : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Model σ X W) (χX χW : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chr F E)
      (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ X W) {r s r' s' : ℕ},
      GlobalTheory.ThK.IsPair B M χX χW om r s r' s' →
        ∀ (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (t : E →ₐ[F] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v),
          ∃ (ι :
            ((Fin n × Fin d → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin d) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) → ℂ),
            M.IsLinW B.ψ t (1 : GL (Fin n) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v)) (1 : GL (Fin d) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v)) ι := by sorry
