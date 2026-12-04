-- Prove2me | Theorems.hex_88.hex_48.Thm_GlobalTheory_BlockSubst_sum_mul_eq_trace
-- name    : GlobalTheory.BlockSubst.sum_mul_eq_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:59:35.036928+00:00
-- url     : https://prove2.me/theorems/8848d356-0007-5e79-bb76-f3bb7fef1ea2
-- title:
--   Block Subst: sum mul eq trace
-- statement:
--   The Block Subst construction uses the sum mul eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialFourierSumFirstBlockBlockDiagonal.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PartialFourierSumFirstBlockBlockDiagonal.lean#L30-L32

import Mathlib
import Definitions.hex_bc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftResMulSub
import Definitions.hex_0f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMatLatSmulBlockLat
import Definitions.hex_86.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumFirstBlockBlockDiagonal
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
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
open GlobalTheory GlobalTheory.BlockSubst

theorem GlobalTheory.BlockSubst.sum_mul_eq_trace {A D : Type} [Fintype A] [Fintype D] {k : Type} [Field k] (X Z : Matrix A D k) :
    ∑ i, ∑ j, X i j * Z i j = trace (X * Zᵀ) := by sorry
