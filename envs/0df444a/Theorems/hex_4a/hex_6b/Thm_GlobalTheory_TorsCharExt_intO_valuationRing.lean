-- Prove2me | Theorems.hex_4a.hex_6b.Thm_GlobalTheory_TorsCharExt_intO_valuationRing
-- name    : GlobalTheory.TorsCharExt.intO_valuationRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:20:04.757174+00:00
-- url     : https://prove2.me/theorems/4a6bb1ea-331b-5e91-bd07-049e7e384ca1
-- title:
--   Tors Char Ext: int O valuation Ring
-- statement:
--   The Tors Char Ext construction uses the int O valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionCharExtendsDivisibleLevel.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionCharExtendsDivisibleLevel.lean#L49-L49

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharEqOfEqOnTorsionStatement
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalFiniteTorsionSplittingStatement
import Definitions.hex_fe.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharacterCocycleDescentStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsAlgClosedFractionFieldStatement
import Definitions.hex_6b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsCharExt
variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]

theorem GlobalTheory.TorsCharExt.intO_valuationRing : ValuationRing ↥(intO C) := by sorry
