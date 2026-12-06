-- Prove2me | Theorems.hex_49.hex_10.Thm_GlobalTheory_RowMoveAt_actO_chi_right
-- name    : GlobalTheory.RowMoveAt.actO_chi_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:59:34.728354+00:00
-- url     : https://prove2.me/theorems/4910aa97-8080-5973-b804-1fbe4fce6c8e
-- title:
--   Row Move At: act O chi right
-- statement:
--   The Row Move At construction uses the act O chi right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ActOChiRight.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ActOChiRight.lean#L59-L65

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_14.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOMemLatOOfHat
import Definitions.hex_39.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIdemAtConjOfOtherPrimeOverSplit
import Definitions.hex_9b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasLocalSmall
import Definitions.hex_8c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenComapProdLev
import Definitions.hex_a4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOChiRight
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory.StdFrames
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.RowMoveAt
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.RowMoveAt.actO_chi_right (j : ℕ) (M : GA D (G.V (.grid (j + 1) D.R.m)))
    (x : WO (G.pS (.chi j D.R.m : Pair T)) (G.pT (.chi j D.R.m : Pair T))) :
    actO _ _ (G.toPair (.chi j D.R.m) 1 M)⁻¹.1 (G.toPair (.chi j D.R.m) 1 M)⁻¹.2 x =
      (x : Matrix _ _ (AE D)) * mt (G.V (.grid (j + 1) D.R.m)) M := by sorry
