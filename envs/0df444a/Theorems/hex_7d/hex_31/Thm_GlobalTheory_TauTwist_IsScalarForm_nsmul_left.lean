-- Prove2me | Theorems.hex_7d.hex_31.Thm_GlobalTheory_TauTwist_IsScalarForm_nsmul_left
-- name    : GlobalTheory.TauTwist.IsScalarForm.nsmul_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:15:50.531664+00:00
-- url     : https://prove2.me/theorems/7d313136-2dd8-5e41-afc5-8869f3ed9a7b
-- title:
--   Is Scalar Form: nsmul left
-- statement:
--   The Is Scalar Form construction uses the nsmul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsScalarFormTraceForm.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsScalarFormTraceForm.lean#L48-L48

import Mathlib
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_38.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsHomDivMulRefine
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable (O : Type) [CommRing O] [StarRing O] {X : Type} [AddCommGroup X] [Module O X] {U U' : Type} [CommGroup U]
  [CommGroup U']
variable {O}
open GlobalTheory.TauTwist.IsScalarForm
variable {t s : X → X → U} (ht : IsScalarForm O t)
include ht

theorem GlobalTheory.TauTwist.IsScalarForm.nsmul_left (n : ℕ) (y x : X) : t (n • y) x = t y x ^ n := by sorry
