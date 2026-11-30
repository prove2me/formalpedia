-- Prove2me | Theorems.hex_89.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_poly_mem_dfb60c0c44a1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_poly_mem_dfb60c0c44a1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:17.96978+00:00
-- url     : https://prove2.me/theorems/895401be-0f9e-5cf9-aea5-89b78d74585b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech poly mem dfb60c0c44a1: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech poly mem dfb60c0c44a1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech poly mem dfb60c0c44a1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech poly mem dfb60c0c44a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L183-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L183-L216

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
variable (S)
variable {S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_poly_mem_dfb60c0c44a1 (c : Unit → ℤ) (hc : 0 ≤ c ()) (i j : ℕ) (p : MRingOver S L)
    (hp : IsMultiHomog p (fun _ => (c ()).toNat + (i + j)))
    (hT : Xc S 0 ^ i * Xc S 1 ^ j ∈ KH.cellMon S c01.1) :
    LocalizedModule.mk (Ideal.Quotient.mk ⊥ p : QM S) (⟨_, hT⟩ : KH.cellMon S c01.1) ∈ cobAt S c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«poly_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_poly_mem_dfb60c0c44a1
