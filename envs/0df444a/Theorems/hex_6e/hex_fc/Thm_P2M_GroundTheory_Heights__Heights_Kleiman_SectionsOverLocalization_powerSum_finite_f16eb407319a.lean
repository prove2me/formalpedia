-- Prove2me | Theorems.hex_6e.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_powerSum_finite_f16eb407319a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_powerSum_finite_f16eb407319a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:20.277785+00:00
-- url     : https://prove2.me/theorems/6efcab94-75dd-5638-83ab-71f35dd0bb36
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization power Sum finite f16eb407319a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization power Sum finite f16eb40731
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization power Sum finite f16eb407319a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization power Sum finite f16eb407319a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FiniteTwistsDegreeFormOfFirst.lean#L33-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FiniteTwistsDegreeFormOfFirst.lean#L33-L84

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
import Definitions.hex_6c.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FiniteTwistsDegreeFormOfFirst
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_powerSum_finite_f16eb407319a {K : Type} [Fintype K] {ι : K → Type} (y : (Σ k, ι k) → Ω) (γ β : K → ℤ) {r : ℕ}
    (η : Fin (r + 1) → Ω) (H : ℕ → Submodule S Ω) (hH : ∀ b : ℕ, H b = secOver S y (γ + b • β))
    {n : ℕ} (deg : Fin n → ℕ) (gen : Fin n → Ω) (hgen : ∀ k, gen k ∈ H (deg k))
    (hle : ∀ b : ℕ, H b ≤ Submodule.span S {z | ∃ (k : Fin n) (f : MvPolynomial (Fin (r + 1)) S) (e : ℕ),
        f.IsHomogeneous e ∧ e + deg k = b ∧ z = aeval η f * gen k}) :
    Module.Finite (IndefiniteRowSideFullHecke.Kleiman2.genRing S η) (IndefiniteRowSideFullHecke.Kleiman2.powerSum S y γ β η) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«powerSum_finite» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_powerSum_finite_f16eb407319a
