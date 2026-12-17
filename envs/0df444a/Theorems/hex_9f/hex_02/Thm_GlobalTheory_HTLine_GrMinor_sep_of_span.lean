-- Prove2me | Theorems.hex_9f.hex_02.Thm_GlobalTheory_HTLine_GrMinor_sep_of_span
-- name    : GlobalTheory.HTLine.GrMinor.sep_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:59:24.337744+00:00
-- url     : https://prove2.me/theorems/9f02c7d8-afb8-5a78-9d3b-2e5c1562c044
-- title:
--   Gr Minor: sep of span
-- statement:
--   The Gr Minor construction uses the sep of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PresentationTangentCombination.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PresentationTangentCombination.lean#L35-L52

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PresentationTangentCombination
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.GrMinor
open GlobalTheory.LineNorm

theorem GlobalTheory.HTLine.GrMinor.sep_of_span {R S : Type} [CommRing R] [Field S] (ψ : R →+* S) (p : ℕ) (hp : (p : S) ≠ 0) {g J : ℕ}
    (h : Fin J → Fin g → R) (N : ℕ) (hN : ∀ i, Pi.single i ((p : R) ^ N) ∈ Submodule.span R (Set.range h))
    (c : Fin g → S) (hc : ∀ j, ∑ i, ψ (h j i) * c i = 0) : c = 0 := by sorry
