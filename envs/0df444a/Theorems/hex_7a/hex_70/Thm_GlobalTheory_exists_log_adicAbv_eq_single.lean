-- Prove2me | Theorems.hex_7a.hex_70.Thm_GlobalTheory_exists_log_adicAbv_eq_single
-- name    : GlobalTheory.exists_log_adicAbv_eq_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:39:11.208405+00:00
-- url     : https://prove2.me/theorems/7a707f70-47a1-5080-b45f-027c87a5e9fa
-- title:
--   Global Theory: exists log adic Abv eq single
-- statement:
--   The Global Theory construction uses the exists log adic Abv eq single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsElementHeightDifference.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsElementHeightDifference.lean#L7-L46

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsElementHeightDifference
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory

theorem GlobalTheory.exists_log_adicAbv_eq_single (F : Type) [Field F] [NumberField F]
    (u : HeightOneSpectrum (𝓞 F)) :
    ∃ (H : ℕ) (π : 𝓞 F), 0 < H ∧ π ≠ 0 ∧
      Real.log (NumberField.HeightOneSpectrum.adicAbv F u (algebraMap (𝓞 F) F π)) =
        -(H : ℝ) * Real.log (Ideal.absNorm u.asIdeal : ℝ) ∧
      ∀ v, v ≠ u →
        Real.log (NumberField.HeightOneSpectrum.adicAbv F v (algebraMap (𝓞 F) F π)) = 0 := by sorry
