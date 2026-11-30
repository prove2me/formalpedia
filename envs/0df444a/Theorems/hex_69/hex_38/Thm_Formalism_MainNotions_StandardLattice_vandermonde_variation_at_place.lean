-- Prove2me | Theorems.hex_69.hex_38.Thm_Formalism_MainNotions_StandardLattice_vandermonde_variation_at_place
-- name    : Formalism.MainNotions.StandardLattice.vandermonde_variation_at_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:49:45.843897+00:00
-- url     : https://prove2.me/theorems/69382da9-a36e-5647-8c41-3b12e3714583
-- title:
--   Standard Lattice: vandermonde variation at place
-- statement:
--   The Standard Lattice construction uses the vandermonde variation at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogVandermondeVariationGeneric.lean#L154-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogVandermondeVariationGeneric.lean#L154-L305

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_11.hex_63.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogVandermondeVariationGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem Formalism.MainNotions.StandardLattice.vandermonde_variation_at_place (D : D7) (sc : Scale) (C0 CY Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hA : DataA D sc C0 CY Δ w)
    (u u' : D.what₂.Word) (ρ : D.what₂.Tau) :
    |Real.log (vand (uColR D u ρ)) - Real.log (vand (uColR D u' ρ))| ≤
      1 / 4 + 2 / 3 * D.R.k * (1 + Real.log D.R.k) := by sorry
