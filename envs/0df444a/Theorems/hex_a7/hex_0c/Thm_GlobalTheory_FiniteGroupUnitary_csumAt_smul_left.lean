-- Prove2me | Theorems.hex_a7.hex_0c.Thm_GlobalTheory_FiniteGroupUnitary_csumAt_smul_left
-- name    : GlobalTheory.FiniteGroupUnitary.csumAt_smul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:33:50.687355+00:00
-- url     : https://prove2.me/theorems/a70c9aba-779c-5770-bf5b-9caabe33ce9d
-- title:
--   Finite Group Unitary: csum At smul left
-- statement:
--   The Finite Group Unitary construction uses the csum At smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteGroupActsUnitarily.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteGroupActsUnitarily.lean#L52-L54

import Mathlib
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitaryAtAllRows
import Definitions.hex_24.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormGoodRowsFiniteGroupActionStatement
import Definitions.hex_35.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupActionStatement
import Definitions.hex_6a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateUnitaryLifts
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Definitions.hex_e6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActsUnitarily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Bridge Formalism.L2.Theta
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FiniteGroupUnitary
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (σ : K →+* ℂ)

theorem GlobalTheory.FiniteGroupUnitary.csumAt_smul_left (a : K) (f f' : S.Cl → S.V) :
    csumAt S σ (a • f) f' = starRingEnd ℂ (σ a) * csumAt S σ f f' := by sorry
