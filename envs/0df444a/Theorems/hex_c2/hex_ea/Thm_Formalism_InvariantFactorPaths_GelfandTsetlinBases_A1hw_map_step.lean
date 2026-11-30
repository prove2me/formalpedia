-- Prove2me | Theorems.hex_c2.hex_ea.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1hw_map_step
-- name    : Formalism.InvariantFactorPaths.GelfandTsetlinBases.A1hw.map_step
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:34:16.572801+00:00
-- url     : https://prove2.me/theorems/c2eacf53-4444-41f6-b66d-5dfdd5ccf69f
-- title:
--   A1hw: map step
-- statement:
--   The A1hw construction uses the map step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/PathProductHighestWeight.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/PathProductHighestWeight.lean#L96-L102

import Mathlib
import Definitions.hex_3a.hex_97.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementA
import Definitions.hex_7f.hex_c0.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementC
import Definitions.hex_44.hex_fb.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_LeIffLtColHeight
import Definitions.hex_6e.hex_65.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ActFormContract
import Definitions.hex_d5.hex_28.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_PathProductHighestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
open Formalism.InvariantFactorPaths.GelfandTsetlinBases.A1hw

theorem Formalism.InvariantFactorPaths.GelfandTsetlinBases.A1hw.map_step {A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A') {n : ℕ} (up : Bool)
    (K : Form A n) (K' : Form A' n) (Xv : Fin n → A) (hK : ∀ J, φ (K J) = K' J) (J : Finset (Fin n)) :
    φ (stepF up K Xv J) = stepF up K' (fun a => φ (Xv a)) J := by sorry
