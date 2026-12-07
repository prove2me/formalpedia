-- Prove2me | Theorems.hex_6c.hex_2a.Thm_GlobalTheory_FiniteGroupUnitary_levEnv_ch_pow
-- name    : GlobalTheory.FiniteGroupUnitary.levEnv_ch_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:04.38492+00:00
-- url     : https://prove2.me/theorems/6c2a8519-eda5-506e-9eaa-d20849f90100
-- title:
--   Finite Group Unitary: lev Env ch pow
-- statement:
--   The Finite Group Unitary construction uses the lev Env ch pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteGroupActsUnitarily.lean#L184-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteGroupActsUnitarily.lean#L184-L192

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
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks]
  [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.FiniteGroupUnitary.levEnv_ch_pow (V : TH.HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank)
    (q : (levEnv V β L).Q) : ∃ n : ℕ, 0 < n ∧ (levEnv V β L).ch q ^ n = 1 := by sorry
