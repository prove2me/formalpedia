-- Prove2me | Theorems.hex_5c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_length_loc_rel_15cef6bf7719
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_length_loc_rel_15cef6bf7719
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:03.3706+00:00
-- url     : https://prove2.me/theorems/5c87a035-924b-5283-bd8a-8d25dccf053c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel length loc rel 15cef6bf7719: P2 M Ground Theory Heights  Heights Hilbert Samuel length loc rel 15cef6bf7719
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel length loc rel 15cef6bf7719 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel length loc rel 15cef6bf7719 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L235-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbertChain.lean#L235-L260

import Mathlib
import Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
import Definitions.hex_fd.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsMPrimeFiltration
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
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
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_length_loc_rel_15cef6bf7719 (P : Ideal R) [P.IsPrime] : ∀ (N : ℕ) (F : Fin (N + 1) → Ideal R)
    (f : Fin N → R) (q : Fin N → Ideal R),
    (∀ j : Fin N, F j.succ = F j.castSucc ⊔ Ideal.span {f j} ∧ (q j).IsPrime ∧
      ∀ g, g ∈ q j ↔ g * f j ∈ F j.castSucc) →
    (∀ j, q j ≤ P → q j = P) →
    Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ F 0)) =
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl (R ⧸ F (Fin.last N))) +
        ((∑ j : Fin N, if q j = P then 1 else 0 : ℕ) : ℕ∞)
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«length_loc_rel» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_length_loc_rel_15cef6bf7719
