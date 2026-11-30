-- Prove2me | Theorems.hex_6a.hex_c6.Thm_P2M_PositivityTheory_Gud_Pf_eq_of_isLSeg__e71ebd49ee5d
-- name    : P2M_PositivityTheory_Gud_Pf_eq_of_isLSeg__e71ebd49ee5d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:37:46.88918+00:00
-- url     : https://prove2.me/theorems/6ac6ac0d-aa9b-4793-a02e-0a395d22f022
-- title:
--   P2 M Positivity Theory Gud Pf eq of is LSeg  e71ebd49ee5d: P2 M Positivity Theory Gud Pf eq of is LSeg  e71ebd49ee5d
-- statement:
--   The P2 M Positivity Theory Gud Pf eq of is LSeg  e71ebd49ee5d construction uses the P2 M Positivity Theory Gud Pf eq of is LSeg  e71ebd49ee5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PNueq.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PNueq.lean#L64-L65

import Mathlib
import Definitions.hex_09.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_AddOneLeOfPrecedes
import Definitions.hex_08.hex_fd.Def_Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_Bridge
import Definitions.hex_cf.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PNueq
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
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_Gud_Pf_eq_of_isLSeg__e71ebd49ee5d {Δ : Segment k} {δ δ' : IrrGL k} (h : IsLSeg Δ δ.rep) (h' : IsLSeg Δ δ'.rep) : δ = δ' := by sorry

alias «PositivityTheory».«Gud».«Pf».«eq_of_isLSeg'» := P2M_PositivityTheory_Gud_Pf_eq_of_isLSeg__e71ebd49ee5d
