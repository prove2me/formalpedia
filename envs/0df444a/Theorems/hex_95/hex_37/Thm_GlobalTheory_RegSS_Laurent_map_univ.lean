-- Prove2me | Theorems.hex_95.hex_37.Thm_GlobalTheory_RegSS_Laurent_map_univ
-- name    : GlobalTheory.RegSS.Laurent.map_univ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:03:56.685015+00:00
-- url     : https://prove2.me/theorems/9537a9b1-44d7-57a6-9624-0289508eedc8
-- title:
--   Laurent: map univ
-- statement:
--   The Laurent construction uses the map univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusLaurentPolynomialPoints.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusLaurentPolynomialPoints.lean#L33-L40

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusLaurentPolynomialPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.Laurent
variable {F : Type} [Field F] {s : ℕ}

theorem GlobalTheory.RegSS.Laurent.map_univ (t : Fin s → Fˣ) (j : Fin s) :
    Units.map (ev t : AddMonoidAlgebra F (Fin s → ℤ) →* F) (univ F s j) = t j := by sorry
