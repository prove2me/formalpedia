-- Prove2me | Theorems.hex_9c.hex_76.Thm_GlobalTheory_Published_HoweDualityFiniteModel_split_one
-- name    : GlobalTheory.Published.HoweDualityFiniteModel.split_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:16:25.836154+00:00
-- url     : https://prove2.me/theorems/9c76eca7-7685-50c9-a158-fed115774ae9
-- title:
--   Howe Duality Finite Model: split one
-- statement:
--   The Howe Duality Finite Model construction uses the split one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConclusionRankZero.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ConclusionRankZero.lean#L50-L54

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
variable {R : Type} [CommRing R] [Invertible (2 : R)] {S : Type} [CommRing S] [Algebra R S] {c : S →ₐ[R] S}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
  [TopologicalSpace R] [TopologicalSpace S] [IsModuleTopology R S] {C : TestClass R}
omit [IsModuleTopology R S] [DecidableEq α]

theorem GlobalTheory.Published.HoweDualityFiniteModel.split_one (ψ : AddChar R ℂ) {ξ : S} {JA : Matrix α α S} {JB : Matrix β β S} [IsEmpty κ]
    (co : Darboux (symp c ξ JA JB) κ) : IsUSplitting C ψ co (actB c) (1 : UG c JB →* Module.End ℂ ((κ → R) → ℂ)) := by sorry
