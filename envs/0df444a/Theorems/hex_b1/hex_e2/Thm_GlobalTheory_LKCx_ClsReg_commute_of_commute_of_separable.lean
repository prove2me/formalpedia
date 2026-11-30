-- Prove2me | Theorems.hex_b1.hex_e2.Thm_GlobalTheory_LKCx_ClsReg_commute_of_commute_of_separable
-- name    : GlobalTheory.LKCx.ClsReg.commute_of_commute_of_separable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:49:40.336112+00:00
-- url     : https://prove2.me/theorems/b1e201ca-6d19-5ae8-8348-250e98513c85
-- title:
--   Cls Reg: commute of commute of separable
-- statement:
--   The Cls Reg construction uses the commute of commute of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsConjOfMinpolyEqOfSeparable.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitsConjOfMinpolyEqOfSeparable.lean#L35-L52

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_ee.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairsSameSimilitude
import Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTwistedUnitCommutes
import Definitions.hex_0d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjugatesAlgebraRelation
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMemOfSpanBaseChange
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Theorems.hex_1d.hex_81.Thm_GroundTheory_Automorphic_commute_of_commute_of_separable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.ClsReg

theorem GlobalTheory.LKCx.ClsReg.commute_of_commute_of_separable {p : ℕ} [Fact p.Prime] (G : HTGroup p) (y₀ : G.C)
    (hsep : (minpoly G.F y₀).Separable) (hdeg : (minpoly G.F y₀).natDegree = G.n) (a b : G.C)
    (ha : Commute a y₀) (hb : Commute b y₀) : Commute a b := by sorry
