-- Prove2me | Theorems.hex_72.hex_55.Thm_GlobalTheory_CompanionTheory_FinitePart_exists_irred_le
-- name    : GlobalTheory.CompanionTheory.FinitePart.exists_irred_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:24:54.678277+00:00
-- url     : https://prove2.me/theorems/72557ba5-b40d-50d3-80d0-1f7effdec798
-- title:
--   Finite Part: exists irred le
-- statement:
--   The Finite Part construction uses the exists irred le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemOfToL2MemIrreducible.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemOfToL2MemIrreducible.lean#L35-L43

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrix
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_29.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalisedCuspFormL2Bounded
import Definitions.hex_1f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantOfLieOneLEqZero
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_ef.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSmoothModuleUnique
import Definitions.hex_8c.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFiniteVectorsHoldsStatement
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_19.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOfToL2MemIrreducible
import Theorems.hex_7c.hex_43.Thm_GlobalTheory_DiscreteSum_EnoughCompact_exists_irred_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.IrredMod
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinitePart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem GlobalTheory.CompanionTheory.FinitePart.exists_irred_le {C : Submodule ℂ (L2 (latticeGL E a) μ)} (hC : IsSubrep (R (latticeGL E a) μ) C)
    (hCc : C ≤ L2cusp μ) (h0 : C ≠ ⊥) : ∃ H ≤ C, IsIrredSubrep (R (latticeGL E a) μ) H := by sorry
