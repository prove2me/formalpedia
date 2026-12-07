-- Prove2me | Theorems.hex_58.hex_65.Thm_PositivityTheory_ThKF0_Chr_e_om_one_eq_om1_one_e
-- name    : PositivityTheory.ThKF0.Chr.e_om_one_eq_om1_one_e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:15.137942+00:00
-- url     : https://prove2.me/theorems/58656295-d7eb-52c2-99b2-2f25e59f5988
-- title:
--   Chr: e om one eq om1 one e
-- statement:
--   The Chr construction uses the e om one eq om1 one e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetNeHerm.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetNeHerm.lean#L107-L114

import Definitions.hex_fe.hex_4b.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_FrOfFrame
import Definitions.hex_d2.hex_99.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetConjMulVec
import Definitions.hex_e8.hex_da.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_ExistsDoubledUnitaryBlock
import Definitions.hex_6e.hex_84.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelInt
import Definitions.hex_09.hex_dc.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_ExistsAdaptedIndexHermitian
import Definitions.hex_bc.hex_5d.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneAd
import Definitions.hex_70.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_DoubledUnitaryCharacterTrivialOfSiegel
import Definitions.hex_94.hex_7e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetNeHerm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open GlobalTheory.Doubling (absE)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
variable {n d n₁ r s r' s' r₁ s₁ j₀ j₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {X₁ : Spc F E n₁} {H : Plane E n n₁} {M₁ : Model σ X₁ W} {om₁ : Rep σ X₁ W}

theorem PositivityTheory.ThKF0.Chr.e_om_one_eq_om1_one_e (hA : Ax (adeleClass F) B.ψ) (hP : IsPair B M χX χW om r s r' s') (hH : H.IsAdapted σ B X X₁ j₀ j₁)
    (hP₁ : IsPair B M₁ χX χW om₁ r₁ s₁ r' s') {e} (he : IsEv B M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e)
    (h : UA σ W.J) : ∀ Φ ∈ schA F (Fin n × Fin d), e (om (1, h) Φ) = om₁ (1, h) (e Φ) := by sorry
