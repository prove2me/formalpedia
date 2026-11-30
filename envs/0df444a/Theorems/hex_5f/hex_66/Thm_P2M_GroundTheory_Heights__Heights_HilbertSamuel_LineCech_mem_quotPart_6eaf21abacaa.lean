-- Prove2me | Theorems.hex_5f.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_quotPart_6eaf21abacaa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_quotPart_6eaf21abacaa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:09:48.894508+00:00
-- url     : https://prove2.me/theorems/5f66f14a-9d43-4753-a822-0f3aec22ca8f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mem quot Part 6eaf21abacaa: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mem quot Part 6eaf21abacaa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mem quot Part 6eaf21abacaa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech mem quot Part 6eaf21abacaa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L102-L108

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_quotPart_6eaf21abacaa (p : MRingOver S L) (c : Unit → ℤ) (n : ℕ) (hc : c () = n)
    (hp : IsMultiHomog p (fun _ => n)) :
    Ideal.Quotient.mk ⊥ p ∈ KH.quotPart S (⊥ : Ideal (MRingOver S L)) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«mem_quotPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_mem_quotPart_6eaf21abacaa
