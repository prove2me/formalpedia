-- Prove2me | Theorems.hex_88.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_prod_X_pow_not_mem_790da492db35
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_prod_X_pow_not_mem_790da492db35
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:37:06.511846+00:00
-- url     : https://prove2.me/theorems/88876b19-06cc-5f52-a9be-33286931ea9b
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite prod X pow not mem 790da492db35: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite prod X pow
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite prod X pow not mem 790da492db35 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Over Loc Fibre Finite prod X pow not mem 790da492db35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFibreFinite.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocFibreFinite.lean#L94-L98

import Mathlib
import Definitions.hex_2e.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFamilyFiniteCut
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_9b.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocalChart
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_88.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingNoetherian
import Definitions.hex_49.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingDimLe
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_31.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocFibreFinite
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {J : Type} {R : Type u} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_prod_X_pow_not_mem_790da492db35 {Q : Ideal (MRing (extIdx ι J) R)} (hQ : Q.IsPrime)
    {e : ∀ o, extIdx ι J o} (he : ∀ o, (X ⟨o, e o⟩ : MRing (extIdx ι J) R) ∉ Q) (b : Option K → ℕ) :
    (∏ o, (X ⟨o, e o⟩ : MRing (extIdx ι J) R) ^ b o) ∉ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpOverLocFibreFinite».«prod_X_pow_not_mem» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_prod_X_pow_not_mem_790da492db35
