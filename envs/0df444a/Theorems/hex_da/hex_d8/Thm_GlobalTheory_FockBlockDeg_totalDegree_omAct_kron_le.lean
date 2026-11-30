-- Prove2me | Theorems.hex_da.hex_d8.Thm_GlobalTheory_FockBlockDeg_totalDegree_omAct_kron_le
-- name    : GlobalTheory.FockBlockDeg.totalDegree_omAct_kron_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:29:24.59503+00:00
-- url     : https://prove2.me/theorems/dad8805d-17ef-492d-974b-5ccf4ade958f
-- title:
--   Fock Block Deg: total Degree om Act kron le
-- statement:
--   The Fock Block Deg construction uses the total Degree om Act kron le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeOmActKronBlockDiagonalLe.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeOmActKronBlockDiagonalLe.lean#L14-L25

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_5e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeOmActKronBlockDiagonalLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockBlockDeg

theorem GlobalTheory.FockBlockDeg.totalDegree_omAct_kron_le : ∀ (p q r s : ℕ) (E : Mat p q), IsKC E → ∀ (d : ℕ) (P : Pol p q r s), P.totalDegree ≤ d → (omAct p q r s (Matrix.kroneckerMap (· * ·) E (Jm r s)) P).totalDegree ≤ d := by sorry
