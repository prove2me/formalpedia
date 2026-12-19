-- Prove2me | Theorems.hex_51.hex_fe.Thm_PositivityTheory_Gud_Symm_Pf_isLSeg_dualCl
-- name    : PositivityTheory.Gud.Symm.Pf.isLSeg_dualCl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:47:17.787397+00:00
-- url     : https://prove2.me/theorems/51fe95f1-b5b3-5705-88e8-f8974fd44fc6
-- title:
--   Pf: is LSeg dual Cl
-- statement:
--   The Pf construction uses the is LSeg dual Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PSSeg.lean#L43-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PSSeg.lean#L43-L77

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentDualPrecedesIff
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
import Definitions.hex_3b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSegmentDualStatement
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_a5.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PSSeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Symm PositivityTheory.Gud.Symm.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 800000

theorem PositivityTheory.Gud.Symm.Pf.isLSeg_dualCl (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {Δ : Segment k} {δ : IrrGL k} (hL : IsLSeg Δ δ.rep) :
    IsLSeg (Zc.segDual Δ) (Zc.dualCl δ).rep := by sorry
