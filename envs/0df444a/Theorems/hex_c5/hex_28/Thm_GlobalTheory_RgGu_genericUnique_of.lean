-- Prove2me | Theorems.hex_c5.hex_28.Thm_GlobalTheory_RgGu_genericUnique_of
-- name    : GlobalTheory.RgGu.genericUnique_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:28:05.223697+00:00
-- url     : https://prove2.me/theorems/c528877b-bb8f-5e37-85ac-2f98facaa571
-- title:
--   Rg Gu: generic Unique of
-- statement:
--   The Rg Gu construction uses the generic Unique of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/GenericUnlinkedGL/ExistsEquivOfMapUnivEq.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/GenericUnlinkedGL/ExistsEquivOfMapUnivEq.lean#L73-L76

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_7f.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSupportRealisedByProductStatement
import Definitions.hex_86.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankProductLeOneStatement
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBoundStatement
import Definitions.hex_ac.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanLocalStatement
import Definitions.hex_c0.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSwapProductGenericStatement
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_25.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_ExistsEquivOfMapUnivEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.RgGu

theorem GlobalTheory.RgGu.genericUnique_of {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hH : GlobalTheory.BZMir.Leib.WhitHeredity k) (hW : GlobalTheory.BZSeg.WhitRankIrr k)
    (hC : GlobalTheory.BZSeg.CuspGeneric k) : GenericUnique k := by sorry
