-- Prove2me | Theorems.hex_4f.hex_fd.Thm_GlobalTheory_NCyc_StrictLoc_isSepClosed
-- name    : GlobalTheory.NCyc.StrictLoc.isSepClosed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:21:46.057874+00:00
-- url     : https://prove2.me/theorems/4ffd1a8f-1380-51b2-a88e-29556e707c3e
-- title:
--   Strict Loc: is Sep Closed
-- statement:
--   The Strict Loc construction uses the is Sep Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsSepClosedResidueFieldPowerSeriesComplex.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsSepClosedResidueFieldPowerSeriesComplex.lean#L33-L33

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.NCyc
attribute [instance] StrictLoc.ring StrictLoc.isLocal
open GlobalTheory.NCyc.StrictLoc
variable {X : Scheme.{0}} {x : X}

theorem GlobalTheory.NCyc.StrictLoc.isSepClosed (L : StrictLoc X x) : IsSepClosed (ResidueField L.A) := by sorry
