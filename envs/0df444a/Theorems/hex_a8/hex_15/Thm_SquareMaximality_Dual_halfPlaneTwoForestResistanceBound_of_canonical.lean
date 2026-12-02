-- Prove2me | Theorems.hex_a8.hex_15.Thm_SquareMaximality_Dual_halfPlaneTwoForestResistanceBound_of_canonical
-- name    : SquareMaximality.Dual.halfPlaneTwoForestResistanceBound_of_canonical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:26:40.940832+00:00
-- url     : https://prove2.me/theorems/a8151ed1-2dd6-5458-a184-f904f8f4a8f5
-- title:
--   Dual: half Plane Two Forest Resistance Bound of canonical
-- statement:
--   The canonical finite-window lower bound implies the original
--   words-on-a-page half-plane estimate.  This theorem contains the corrected
--   Rayleigh direction: the terminal component of the prefix embeds into the
--   larger canonical window, hence window resistance is no larger.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L2212-L2290
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L2212-L2290

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.halfPlaneTwoForestResistanceBound_of_canonical
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {κ : ℝ} (hcanonical : CanonicalHalfPlaneMultiplierLowerBound κ) :
    HalfPlaneTwoForestResistanceBound κ := by sorry
