-- Prove2me | Theorems.hex_7f.hex_24.Thm_GlobalTheory_CompanionTheory_UnipotentNormalizer_conj_blkU
-- name    : GlobalTheory.CompanionTheory.UnipotentNormalizer.conj_blkU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:15:29.419521+00:00
-- url     : https://prove2.me/theorems/7f2405ce-e2a4-5f01-baf2-e2d7a6148bd5
-- title:
--   Unipotent Normalizer: conj blk U
-- statement:
--   The Unipotent Normalizer construction uses the conj blk U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralVecSmul.lean#L47-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralVecSmul.lean#L47-L69

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_a9.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CountingPairs
import Definitions.hex_ff.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralVecSmul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS PositivityTheory.AdelicQuotientData
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnipotentNormalizer
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem GlobalTheory.CompanionTheory.UnipotentNormalizer.conj_blkU {R : Type} [CommRing R] (D : GL (Fin k) R) (u : Fin k → Rˣ)
    (hD : D.val = diagonal fun i => (u i : R)) {r m : ℕ} (x : UnipotentBlockColumnIndex k r m → R) :
    D * blkU x * D⁻¹ = blkU (fun t => ((u t.1.1 * (u t.1.2)⁻¹ : Rˣ) : R) * x t) := by sorry
