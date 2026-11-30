-- Prove2me | Theorems.hex_83.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_segreFlat_eq_monomial_c48ccae80b37
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_segreFlat_eq_monomial_c48ccae80b37
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:52.89714+00:00
-- url     : https://prove2.me/theorems/83feef01-6adf-56f4-b889-7db1bd5e56a7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists segre Flat eq monomial c48ccae80b37: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists segre F
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists segre Flat eq monomial c48ccae80b37 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists segre Flat eq monomial c48ccae80b37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L164-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L164-L227

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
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
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (R : Type*) [CommRing R]
variable {ι R}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_segreFlat_eq_monomial_c48ccae80b37 (m₀ : ℕ) : ∀ (m : K → ℕ) (e : (Σ k, ι k) →₀ ℕ),
    Finsupp.weight (blockWeight ι) e = m + (fun _ => m₀) →
    ∃ g : MRing (segreIdx ι) R,
      IsWeightedHomogeneous (blockWeight (segreIdx ι)) g (Sum.elim (fun _ => m₀) m) ∧
      segreFlat ι R g = monomial e 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_segreFlat_eq_monomial» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_segreFlat_eq_monomial_c48ccae80b37
