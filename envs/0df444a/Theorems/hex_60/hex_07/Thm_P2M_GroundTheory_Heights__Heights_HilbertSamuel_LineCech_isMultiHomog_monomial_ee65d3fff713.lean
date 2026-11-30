-- Prove2me | Theorems.hex_60.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_monomial_ee65d3fff713
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_monomial_ee65d3fff713
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:53.336864+00:00
-- url     : https://prove2.me/theorems/600705e5-53a7-5bc5-bbbe-1b17cded3310
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech is Multi Homog monomial ee65d3fff713: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech is Multi Homog monomial ee65d3fff713
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech is Multi Homog monomial ee65d3fff713 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech is Multi Homog monomial ee65d3fff713 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L87-L94

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_monomial_ee65d3fff713 {μ : (Σ _ : Unit, Fin 2) →₀ ℕ} {n : ℕ} (h : μ ⟨(), 0⟩ + μ ⟨(), 1⟩ = n) (s : S) :
    IsMultiHomog (ι := L) (monomial μ s : MRingOver S L) (fun _ => n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«isMultiHomog_monomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_monomial_ee65d3fff713
