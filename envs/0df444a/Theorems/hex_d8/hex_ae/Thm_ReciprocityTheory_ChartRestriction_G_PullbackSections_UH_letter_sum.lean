-- Prove2me | Theorems.hex_d8.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_UH_letter_sum
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.letter_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:12.094123+00:00
-- url     : https://prove2.me/theorems/d8aeebd5-a144-5a86-a8d5-5e4ccefffbb3
-- title:
--   UH: letter sum
-- statement:
--   The UH construction uses the letter sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmE.lean#L38-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/UnitHmE.lean#L38-L71

import Definitions.hex_70.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmD
import Definitions.hex_8f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.UH
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.UH.letter_sum (c : Coeff l) (σ : c.F →+* ℂ) (hσ : GoodEmb c σ) (Dw : Datum H) {g : ℕ}
    (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)) (Ψ : Finset (E →+* ℂ))
    (hΨ : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ τ (H.rt : E) = H.rt0)
    (hcm : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ conjEmb τ ∉ Ψ) (G : (E →+* ℂ) → ℕ → ℝ) :
    ∑ j : Fin g, G (relab c σ (e j).1) (e j).2 =
      ∑ τ ∈ Ψ, ((∑ n ∈ Finset.range Dw.p, G τ n) + ∑ n ∈ Finset.range Dw.q, G (conjEmb τ) n) := by sorry
