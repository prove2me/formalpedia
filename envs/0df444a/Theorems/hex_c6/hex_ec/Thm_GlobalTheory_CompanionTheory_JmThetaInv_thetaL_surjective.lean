-- Prove2me | Theorems.hex_c6.hex_ec.Thm_GlobalTheory_CompanionTheory_JmThetaInv_thetaL_surjective
-- name    : GlobalTheory.CompanionTheory.JmThetaInv.thetaL_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:43:40.594757+00:00
-- url     : https://prove2.me/theorems/c6ecd180-2666-5c25-ab6a-5c647d81dd73
-- title:
--   Jm Theta Inv: theta L surjective
-- statement:
--   The Jm Theta Inv construction uses the theta L surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JmThetaHolds.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JmThetaHolds.lean#L28-L38

import Mathlib
import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_de.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissible
import Definitions.hex_09.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JmThetaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.CompanionTheory.ThetaProd
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JmThetaInv
variable {A : Type} [CommRing A]

theorem GlobalTheory.CompanionTheory.JmThetaInv.thetaL_surjective {h : ℕ} (d : Fin h → ℕ) : Function.Surjective (thetaL (A := A) d) := by sorry
