-- Prove2me | Theorems.hex_7d.hex_ec.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Branch_gtBox_anti
-- name    : Formalism.InvariantFactorPaths.GelfandTsetlinBases.Branch.gtBox_anti
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:56:43.168164+00:00
-- url     : https://prove2.me/theorems/7decaa68-1fb4-421c-85a8-ac189eff065d
-- title:
--   Branch: gt Box anti
-- statement:
--   The Branch construction uses the gt Box anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/Branch.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/Branch.lean#L202-L210

import Mathlib
import Definitions.hex_4a.hex_b0.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementP
import Definitions.hex_44.hex_fb.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_LeIffLtColHeight
import Definitions.hex_d1.hex_f1.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_LinearIndependentOfLead
import Definitions.hex_ac.hex_46.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_Branch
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
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
open Formalism.InvariantFactorPaths.GelfandTsetlinBases.Branch

theorem Formalism.InvariantFactorPaths.GelfandTsetlinBases.Branch.gtBox_anti {n : ℕ} {μ : Fin (n + 1) → ℤ} {κ : Fin n → ℤ} (hμ : Antitone μ) (hκ : κ ∈ gtBox μ) :
    Antitone κ := by sorry
