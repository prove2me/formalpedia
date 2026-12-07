-- Prove2me | Theorems.hex_53.hex_c0.Thm_GlobalTheory_BigTop_Fun_IntTie_gBig_dep
-- name    : GlobalTheory.BigTop.Fun.IntTie.gBig_dep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:49:11.106482+00:00
-- url     : https://prove2.me/theorems/53c0add1-612f-508a-bc59-c97af7346204
-- title:
--   Int Tie: g Big dep
-- statement:
--   The Int Tie construction uses the g Big dep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityFittedIdentity.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralityFittedIdentity.lean#L16-L22

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_38.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FittedTiesBoundEventualStatement
import Definitions.hex_33.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityFittedIdentity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField
open Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.IntTie

theorem GlobalTheory.BigTop.Fun.IntTie.gBig_dep {Q : GP} (h : GBig @Q) :
    GBig fun {D} {T} {Lc} {sc} G μ₀ C x b => 1 ≤ sc.cDep ∧ sc.cDep ≤ C ∧ @Q D T Lc sc G μ₀ C x b := by sorry
