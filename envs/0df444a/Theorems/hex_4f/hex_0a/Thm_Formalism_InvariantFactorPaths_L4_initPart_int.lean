-- Prove2me | Theorems.hex_4f.hex_0a.Thm_Formalism_InvariantFactorPaths_L4_initPart_int
-- name    : Formalism.InvariantFactorPaths.L4.initPart_int
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:41:05.469331+00:00
-- url     : https://prove2.me/theorems/4f0a5f2a-5cd9-4445-8a90-057fedd7cc50
-- title:
--   L4: init Part int
-- statement:
--   The L4 construction uses the init Part int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/InitPartZeroXMul.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/InitPartZeroXMul.lean#L53-L61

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

theorem Formalism.InvariantFactorPaths.L4.initPart_int (v : σ) (e : ℕ) (f : MvPolynomial σ ℚ_[p]) (hf : f ∈ IntPol p σ) :
    initPart v e f ∈ IntPol p σ := by sorry
