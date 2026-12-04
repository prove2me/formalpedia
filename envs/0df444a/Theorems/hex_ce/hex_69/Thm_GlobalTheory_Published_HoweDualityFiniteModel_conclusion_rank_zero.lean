-- Prove2me | Theorems.hex_ce.hex_69.Thm_GlobalTheory_Published_HoweDualityFiniteModel_conclusion_rank_zero
-- name    : GlobalTheory.Published.HoweDualityFiniteModel.conclusion_rank_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:13.615613+00:00
-- url     : https://prove2.me/theorems/ce695952-ae90-5b98-8b16-0e4629ed0723
-- title:
--   Howe Duality Finite Model: conclusion rank zero
-- statement:
--   The Howe Duality Finite Model construction uses the conclusion rank zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConclusionRankZero.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConclusionRankZero.lean#L28-L41

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_87.hex_51.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclRankZeroRight
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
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

theorem GlobalTheory.Published.HoweDualityFiniteModel.conclusion_rank_zero [IsEmpty (Fin n × Fin d)] (om : Rep σ X W) (v : Pl F) :
    (∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ _), StrictMono N → (∀ i, ThetaSub om v (N i)) → m ≤ L) ∧
      ∀ N N', ThetaSub om v N → ThetaSub om v N' → N ≠ SB _ → N' ≠ SB _ → N ⊔ N' ≠ SB _ := by sorry
