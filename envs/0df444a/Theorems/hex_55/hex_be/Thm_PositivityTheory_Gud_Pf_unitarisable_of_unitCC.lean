-- Prove2me | Theorems.hex_55.hex_be.Thm_PositivityTheory_Gud_Pf_unitarisable_of_unitCC
-- name    : PositivityTheory.Gud.Pf.unitarisable_of_unitCC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:47:27.026343+00:00
-- url     : https://prove2.me/theorems/55be366c-c128-564f-96a8-b94fb964628f
-- title:
--   Pf: unitarisable of unit CC
-- statement:
--   The Pf construction uses the unitarisable of unit CC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PUnit.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/GenericUnitaryDual/PUnit.lean#L18-L25

import Mathlib
import Definitions.hex_58.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenUnitCCOf
import Definitions.hex_38.hex_65.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_Development
import Definitions.hex_0b.hex_71.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopStd
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_4a.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableUnitarizableStatement
import Definitions.hex_88.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetAllStatement
import Definitions.hex_d8.hex_57.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PUnit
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

theorem PositivityTheory.Gud.Pf.unitarisable_of_unitCC [CharZero k] {Δ : Segment k} {δ : IrrGL k} (hL : IsLSeg Δ δ.rep)
    (hU : PositivityTheory.RgUd.UOrder.UnitCC δ.rep) : IsUnitarisable δ.rep := by sorry
