-- Prove2me | Theorems.hex_d8.hex_23.Thm_GlobalTheory_T_compactChain_topPair_movedVector_rowCharacter
-- name    : GlobalTheory.T.compactChain_topPair_movedVector_rowCharacter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:42:30.973102+00:00
-- url     : https://prove2.me/theorems/d823e35f-5feb-5945-aee5-fa11205c00c2
-- title:
--   T: compact Chain top Pair moved Vector row Character
-- statement:
--   The T construction uses the compact Chain top Pair moved Vector row Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactChainTopPairMovedVectorRowCharacterStatement.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactChainTopPairMovedVectorRowCharacterStatement.lean#L13-L18

import Mathlib
import Definitions.hex_1c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactChainTopPairMovedVectorRowCharacter
import Mathlib
import Definitions.hex_ca.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqConjOfInFrame
import Definitions.hex_58.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactChainTopPairMovedVectorRowCharacterStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.compactChain_topPair_movedVector_rowCharacter : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ0 : T}, L.Is μ0 →
    ∀ (W : G.Weil) {U : Set T} (S : GridChoice W U) (g : Gc D.what₂.Tau (GlobalTheory.RowReal.rowSizes D)) (t : T) (j : Fin D.R.m)
    (d : FinDatum G t (.top t j)), S.Z.HasVec d →
    W.om (.top t j) (G.toPair (.top t j) (GlobalTheory.RowReal.ptTop W g j) (GlobalTheory.RowReal.ptTop W g (j + 1))) (movedVec t S d) =
      GlobalTheory.RowReal.rowScal (GlobalTheory.RowReal.rowEntries D sc.cGap) j g • movedVec t S d := by sorry
