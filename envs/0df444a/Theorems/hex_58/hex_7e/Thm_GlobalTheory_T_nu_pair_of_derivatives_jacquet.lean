-- Prove2me | Theorems.hex_58.hex_7e.Thm_GlobalTheory_T_nu_pair_of_derivatives_jacquet
-- name    : GlobalTheory.T.nu_pair_of_derivatives_jacquet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:37:23.713616+00:00
-- url     : https://prove2.me/theorems/587eb4b0-5f49-55c1-8ae7-4837eca54abe
-- title:
--   T: nu pair of derivatives jacquet
-- statement:
--   The T construction uses the nu pair of derivatives jacquet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NuPairOfDerivativesJacquetStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NuPairOfDerivativesJacquetStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bd.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NuPairOfDerivativesJacquet
import Definitions.hex_f8.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivSub
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_28.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NuPairOfDerivativesJacquetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nu_pair_of_derivatives_jacquet : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → GlobalTheory.BZSeg.DerivJac k → GlobalTheory.BZSeg.JmTheta k → GlobalTheory.BZSeg.DerivSub k → GlobalTheory.BZSeg.NuPair k := by sorry
