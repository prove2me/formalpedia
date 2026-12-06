-- Prove2me | Theorems.hex_7a.hex_e3.Thm_GlobalTheory_T_exists_integral_inverse_at_splitPlaces_of_units
-- name    : GlobalTheory.T.exists_integral_inverse_at_splitPlaces_of_units
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:20:00.738769+00:00
-- url     : https://prove2.me/theorems/7ae3366f-6349-5b70-8b9d-0fcdf15ebe63
-- title:
--   T: exists integral inverse at split Places of units
-- statement:
--   The T construction uses the exists integral inverse at split Places of units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIntegralInverseAtSplitPlacesOfUnitsStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIntegralInverseAtSplitPlacesOfUnitsStatement.lean#L14-L15

import Mathlib
import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseAtSplitPlacesOfUnits
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_46.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseAtSplitPlacesOfUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_integral_inverse_at_splitPlaces_of_units : ∀ {D : D7} (Z : Finset (Pl D.host.E)) (e : AE D), IsIdemSum e Z → ∀ (a : EAf D) (ha : a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E), (∀ PP ∈ Z, IsUnit (Formalism.L2.DIV.resS D.host.F PP ⟨a, ha⟩)) → ∃ w ∈ Formalism.L2.Herm.intAf D.host.F D.host.E, a * w * toEAf D e = toEAf D e := by sorry
