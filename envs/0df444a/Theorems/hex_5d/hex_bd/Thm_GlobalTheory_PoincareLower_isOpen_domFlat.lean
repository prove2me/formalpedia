-- Prove2me | Theorems.hex_5d.hex_bd.Thm_GlobalTheory_PoincareLower_isOpen_domFlat
-- name    : GlobalTheory.PoincareLower.isOpen_domFlat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:07:01.963022+00:00
-- url     : https://prove2.me/theorems/5dbd01e8-5167-5425-86b7-d2bae3800572
-- title:
--   Poincare Lower: is Open dom Flat
-- statement:
--   The Poincare Lower construction uses the is Open dom Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BetaLowerAndSmul.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BetaLowerAndSmul.lean#L49-L55

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.PoincareLower
open Topology Filter
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.PoincareLower.isOpen_domFlat : IsOpen (DomFlat ι p q) := by sorry
