-- Prove2me | Theorems.hex_8b.hex_b0.Thm_Formalism_InvariantFactorPaths_L4_exists_div
-- name    : Formalism.InvariantFactorPaths.L4.exists_div
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:40:26.830899+00:00
-- url     : https://prove2.me/theorems/8bb02471-1e2c-4b49-b8af-ba7bbaad0d4f
-- title:
--   L4: exists div
-- statement:
--   The L4 construction uses the exists div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/InitPartZeroXMul.lean#L96-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/InitPartZeroXMul.lean#L96-L121

import Definitions.hex_bd.hex_bb.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_ShiftLastLetterThresholds
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_f6.hex_bc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_MeanGam
import Definitions.hex_40.hex_eb.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_InitPartZeroXMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {σ : Type}

theorem Formalism.InvariantFactorPaths.L4.exists_div (v : σ) (h : MvPolynomial σ ℚ_[p]) :
    ∃ a, h = initPart v 0 h + X v * a ∧ (h ∈ IntPol p σ → a ∈ IntPol p σ) := by sorry
