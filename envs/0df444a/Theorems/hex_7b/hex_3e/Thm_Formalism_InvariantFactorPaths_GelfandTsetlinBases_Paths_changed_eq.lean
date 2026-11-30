-- Prove2me | Theorems.hex_7b.hex_3e.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Paths_changed_eq
-- name    : Formalism.InvariantFactorPaths.GelfandTsetlinBases.Paths.changed_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:56:31.013163+00:00
-- url     : https://prove2.me/theorems/7b3ebe6b-1cdd-4bb9-97bf-afda85ba66db
-- title:
--   Paths: changed eq
-- statement:
--   The Paths construction uses the changed eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/LeIffLtColHeight.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/JacobiPathWeights/JacobiMinorProofs/LeIffLtColHeight.lean#L81-L102

import Mathlib
import Definitions.hex_3a.hex_97.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_StatementA
import Definitions.hex_44.hex_fb.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_LeIffLtColHeight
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
open Paths
open Formalism.InvariantFactorPaths.GelfandTsetlinBases.Paths

theorem Formalism.InvariantFactorPaths.GelfandTsetlinBases.Paths.changed_eq {n : ℕ} {ν μ : Fin n → ℤ} {b : ℕ} (hν : Antitone ν) (hμ : Antitone μ)
    (hs : HStrip ν μ b) :
    {c : ℤ | colHeight ν c ≠ colHeight μ c} =
      ↑(univ.biUnion fun m : Fin n => Finset.Ioc (μ m) (ν m)) := by sorry
