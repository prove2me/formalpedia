-- Prove2me | Theorems.hex_c0.hex_ba.Thm_GlobalTheory_RgGu_Unl_lUnlinkedIrr_pole
-- name    : GlobalTheory.RgGu.Unl.lUnlinkedIrr_pole
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:13:08.217977+00:00
-- url     : https://prove2.me/theorems/c0ba4c06-fba1-5abd-a12d-ca4a0d09925e
-- title:
--   Unl: l Unlinked Irr pole
-- statement:
--   The Unl construction uses the l Unlinked Irr pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/UnlinkedIrreducibility/LUnlinkedCommPole.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/UnlinkedIrreducibility/LUnlinkedCommPole.lean#L11-L21

import Mathlib
import Definitions.hex_c7.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedIrrOfHeredity
import Definitions.hex_f3.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPairIrr
import Definitions.hex_85.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetAll
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_1d.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedCommPole
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Unl

theorem GlobalTheory.RgGu.Unl.lUnlinkedIrr_pole (hZ : GlobalTheory.Published.SegmentRepresentation) :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      GlobalTheory.BZSeg.LUnlinkedIrr k := by sorry
