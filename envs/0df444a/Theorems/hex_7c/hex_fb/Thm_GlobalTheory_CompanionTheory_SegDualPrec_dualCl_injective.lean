-- Prove2me | Theorems.hex_7c.hex_fb.Thm_GlobalTheory_CompanionTheory_SegDualPrec_dualCl_injective
-- name    : GlobalTheory.CompanionTheory.SegDualPrec.dualCl_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:00:36.805035+00:00
-- url     : https://prove2.me/theorems/7cfb51fa-df09-5626-b50f-d6ecf6dfa469
-- title:
--   Seg Dual Prec: dual Cl injective
-- statement:
--   The Seg Dual Prec construction uses the dual Cl injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentDualPrecedesIff.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentDualPrecedesIff.lean#L65-L66

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_c5.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassCuspidalStatement
import Definitions.hex_fe.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutiveStatement
import Definitions.hex_13.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNegStatement
import Definitions.hex_84.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentDualPrecedesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegDualPrec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (hc : ∀ x : IrrGL k, x.IsCusp → (dualCl x).IsCusp)
include hc
variable (hn : ∀ (x : IrrGL k) (s : ℂ), dualCl (x.nu s) = (dualCl x).nu (-s))
include hn
variable (hd : ∀ x : IrrGL k, dualCl (dualCl x) = x)
include hd

theorem GlobalTheory.CompanionTheory.SegDualPrec.dualCl_injective : Function.Injective (dualCl : IrrGL k → IrrGL k) := by sorry
