-- Prove2me | Theorems.hex_b5.hex_55.Thm_GlobalTheory_Published_HoweDualityFiniteModel_hyps_rank_zero
-- name    : GlobalTheory.Published.HoweDualityFiniteModel.hyps_rank_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:29.694772+00:00
-- url     : https://prove2.me/theorems/b55539f0-66b6-5644-a686-b7e33a272afa
-- title:
--   Howe Duality Finite Model: hyps rank zero
-- statement:
--   The Howe Duality Finite Model construction uses the hyps rank zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConclusionRankZero.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConclusionRankZero.lean#L69-L76

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_87.hex_51.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclRankZeroRight
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.HoweDualityFiniteModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.Published.HoweDualityFiniteModel.hyps_rank_zero (X : Spc F E 0) (W : Spc F E d) (hd : Even d) (ψ : AddChar (AF F) ℂ) :
    ∃ (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W),
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χX 0 ∧
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χW d ∧ IsHecke F E χX ∧ IsHecke F E χW ∧
      M.IsWeil ψ χX χW om := by sorry
