-- Prove2me | Theorems.hex_7c.hex_8f.Thm_GlobalTheory_T_unitaryAdelic_eq_componentAtPlace_mul_offPlace
-- name    : GlobalTheory.T.unitaryAdelic_eq_componentAtPlace_mul_offPlace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:12:52.773053+00:00
-- url     : https://prove2.me/theorems/7c8f5bcb-d685-5d5e-b119-56c452a45e32
-- title:
--   T: unitary Adelic eq component At Place mul off Place
-- statement:
--   The T construction uses the unitary Adelic eq component At Place mul off Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAdelicEqComponentAtPlaceMulOffPlaceStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryAdelicEqComponentAtPlaceMulOffPlaceStatement.lean#L13-L14

import Mathlib
import Definitions.hex_88.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicEqComponentAtPlaceMulOffPlace
import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicEqComponentAtPlaceMulOffPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory.FinPl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryAdelic_eq_componentAtPlace_mul_offPlace : ∀ (D : D7) (S : HSp D) (h : GA D S) (v : Pl D), ∃ hv ∈ grpAt S (· = v), ∃ h' ∈ grpOff S (· = v), h = hv * h' := by sorry
