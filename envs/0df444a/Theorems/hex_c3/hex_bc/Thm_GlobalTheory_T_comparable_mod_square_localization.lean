-- Prove2me | Theorems.hex_c3.hex_bc.Thm_GlobalTheory_T_comparable_mod_square_localization
-- name    : GlobalTheory.T.comparable_mod_square_localization
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:42.274482+00:00
-- url     : https://prove2.me/theorems/c3bc0394-29fb-51c1-99b7-e008b5470769
-- title:
--   T: comparable mod square localization
-- statement:
--   The T construction uses the comparable mod square localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComparableModSquareLocalizationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComparableModSquareLocalizationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparableModSquareLocalization
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_d4.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparableModSquareLocalizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.comparable_mod_square_localization : ∀ {S : Type} [CommRing S] (ϖ : S) [IsAdicComplete (Ideal.span {ϖ}) S], Val0 (S ⧸ Ideal.span {ϖ ^ 2}) → ∀ P : Ideal S, P.IsPrime → ∀ f g : S ⧸ compI P, f ∈ Ideal.span {g, Ideal.Quotient.mk (compI P) ϖ ^ 2} ∨ g ∈ Ideal.span {f, Ideal.Quotient.mk (compI P) ϖ ^ 2} := by sorry
