-- Prove2me | Theorems.hex_a7.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_notMem_prime_of_forall_7797dcc2a95a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_notMem_prime_of_forall_7797dcc2a95a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:35:16.803143+00:00
-- url     : https://prove2.me/theorems/a7a91761-c5fb-5c52-9230-130f80ef1c44
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod not Mem prime of forall 7797dcc2a95a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod not Mem pr
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod not Mem prime of forall 7797dcc2a95a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod not Mem prime of forall 7797dcc2a95a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ProdNotMemPrimeOfForall.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ProdNotMemPrimeOfForall.lean#L16-L24

import Mathlib
import Definitions.hex_27.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherLast
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_43.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ProdNotMemPrimeOfForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_notMem_prime_of_forall_7797dcc2a95a {K : Type} [Fintype K] {A : Subalgebra S Ω} {p : Ideal A} (hp : p.IsPrime)
    (f : K → Ω) (hf : ∀ k, f k ∈ A) (hnot : ∀ k, (⟨f k, hf k⟩ : A) ∉ p) :
    (⟨∏ k, f k, prod_mem fun k _ => hf k⟩ : A) ∉ p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_notMem_prime_of_forall» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_notMem_prime_of_forall_7797dcc2a95a
