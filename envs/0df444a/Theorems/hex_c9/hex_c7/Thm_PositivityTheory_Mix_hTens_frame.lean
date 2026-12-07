-- Prove2me | Theorems.hex_c9.hex_c7.Thm_PositivityTheory_Mix_hTens_frame
-- name    : PositivityTheory.Mix.hTens_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:32:46.186697+00:00
-- url     : https://prove2.me/theorems/c9c7e284-59d1-594c-b5ab-433ed668b200
-- title:
--   Mix: h Tens frame
-- statement:
--   The Mix construction uses the h Tens frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/AdaptedIndexVectorCompatibility.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/AdaptedIndexVectorCompatibility.lean#L21-L39

import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_56.hex_9a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptedIndexVectorCompatibility
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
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
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.Mix
open Adapt GlobalTheory.LatVac
open scoped GlobalTheory.VacAny
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {n n₁ d j₀ j₁ r s r' s' : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {W : Spc F E d} {H : Plane E n n₁}

theorem PositivityTheory.Mix.hTens_frame (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hH : H.IsAdapted σ B X X₁ j₀ j₁) (J' : Matrix (Fin d) (Fin d) (AE F E))
    (w w' : Matrix (Fin n₁ ⊕ Fin 2) (Fin d) (AE F E)) : hTens (cA σ) (incM F X.J) J' (incM F (frame H) * w) (incM F (frame H) * w') =
      ∑ j, ∑ l, w (.inr 1) j * J' j l * cA σ (w' (.inr 0) l) + ∑ j, ∑ l, w (.inr 0) j * J' j l * cA σ (w' (.inr 1) l) +
        hTens (cA σ) (incM F X₁.J) J' (w.submatrix .inl id) (w'.submatrix .inl id) := by sorry
