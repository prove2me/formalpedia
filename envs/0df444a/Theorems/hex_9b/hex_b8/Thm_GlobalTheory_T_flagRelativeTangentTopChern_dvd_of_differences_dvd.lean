-- Prove2me | Theorems.hex_9b.hex_b8.Thm_GlobalTheory_T_flagRelativeTangentTopChern_dvd_of_differences_dvd
-- name    : GlobalTheory.T.flagRelativeTangentTopChern_dvd_of_differences_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:34:32.110392+00:00
-- url     : https://prove2.me/theorems/9bb81412-7d28-58a2-b3b7-76bdbef888f6
-- title:
--   T: flag Relative Tangent Top Chern dvd of differences dvd
-- statement:
--   The T construction uses the flag Relative Tangent Top Chern dvd of differences dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernDvdOfDifferencesDvdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernDvdOfDifferencesDvdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernDvdOfDifferencesDvd
import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_4b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernDvdOfDifferencesDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flagRelativeTangentTopChern_dvd_of_differences_dvd : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (P : MvPolynomial (Root m) ℝ), (∀ (τ : ι) (i j : Fin (m τ)), i < j → (X ⟨τ, j⟩ - X ⟨τ, i⟩ : MvPolynomial (Root m) ℝ) ∣ P) → rootDiscr m ∣ P := by sorry
