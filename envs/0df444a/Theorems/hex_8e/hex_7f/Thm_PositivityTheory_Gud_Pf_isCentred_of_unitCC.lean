-- Prove2me | Theorems.hex_8e.hex_7f.Thm_PositivityTheory_Gud_Pf_isCentred_of_unitCC
-- name    : PositivityTheory.Gud.Pf.isCentred_of_unitCC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:30:45.24439+00:00
-- url     : https://prove2.me/theorems/8e7f062b-cc3c-5c06-ae9b-fa49822602dd
-- title:
--   Pf: is Centred of unit CC
-- statement:
--   The Pf construction uses the is Centred of unit CC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PCentred.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PCentred.lean#L13-L15

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_NormEqOneOfIsUnitarisableU
import Definitions.hex_04.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_Centred
import Definitions.hex_39.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PCentred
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

theorem PositivityTheory.Gud.Pf.isCentred_of_unitCC {Δ : Segment k} {δ : IrrGL k} (hL : IsLSeg Δ δ.rep)
    (hU : PositivityTheory.RgUd.UOrder.UnitCC δ.rep) : PositivityTheory.UdReth2.IsCentred Δ := by sorry
