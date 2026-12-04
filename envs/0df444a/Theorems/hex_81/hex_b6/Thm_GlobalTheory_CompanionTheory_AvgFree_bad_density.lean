-- Prove2me | Theorems.hex_81.hex_b6.Thm_GlobalTheory_CompanionTheory_AvgFree_bad_density
-- name    : GlobalTheory.CompanionTheory.AvgFree.bad_density
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:53:17.716683+00:00
-- url     : https://prove2.me/theorems/81b63522-ff22-506d-ab93-1809faad1bd9
-- title:
--   Avg Free: bad density
-- statement:
--   The Avg Free construction uses the bad density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSiegelWeilUnramifiedMeasure.lean#L140-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalSiegelWeilUnramifiedMeasure.lean#L140-L295

import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_1e.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOrderDataExistAtPlaceStatement
import Definitions.hex_50.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSetContainedInLatticeStatement
import Definitions.hex_57.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeVolumeOrderDataStatement
import Definitions.hex_03.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeGaussSumEstimateStatement
import Definitions.hex_71.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeQuadraticIntegralStatement
import Definitions.hex_c8.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeCharacterIntegralStatement
import Definitions.hex_60.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderConjugationStableStatement
import Definitions.hex_dc.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingVolumeByUnitStatement
import Definitions.hex_0e.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderStableIntegralStructureStatement
import Definitions.hex_29.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnitStatement
import Definitions.hex_51.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFibreMeasureUnramifiedFormulaStatement
import Definitions.hex_24.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundByRecursionStatement
import Definitions.hex_e3.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFibreMeasureUnramifiedVolumeStatement
import Definitions.hex_ce.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSiegelWeilUnramifiedMeasure
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory

theorem GlobalTheory.CompanionTheory.AvgFree.bad_density : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (lv : Measure (Fv F v)), GlobalTheory.CompanionTheory.SW.IsStdV v lv → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (n : ℕ), 0 < n → 2 * n < M → ∀ (O : Subring (Fv F v ⊗[F] E)) (S : Finset ((Fv F v ⊗[F] E)ˣ × (Fv F v ⊗[F] E))), IsOrdData (Fv F v) σ b lv O S → ∀ L : Submodule O (Fv F v ⊗[F] E), IsCompact (L : Set (Fv F v ⊗[F] E)) → IsOpen (L : Set (Fv F v ⊗[F] E)) → ∃ (ι : Type) (I : ℕ → Finset ι) (α β : ℕ → ι → ℝ≥0) (ρ : ℕ → ℝ≥0), Filter.Tendsto ρ Filter.atTop (nhds 0) ∧ (∀ j, ∑ i ∈ I j, α j i * β j i ≤ ρ j ∧ ∑ i ∈ I j, α j i ≤ ρ j) ∧ ∀ (j : ℕ) (Y : Set (HermR (Fv F v) σ n)), MeasurableSet Y → ∃ Z : ι → Set (HermR (Fv F v) σ n), (∀ i ∈ I j, MeasurableSet (Z i) ∧ (GlobalTheory.CompanionTheory.SW.coordHerm (Fv F v) σ b lv n) (Z i) = β j i * (GlobalTheory.CompanionTheory.SW.coordHerm (Fv F v) σ b lv n) Y) ∧ (GlobalTheory.CompanionTheory.SW.coordW (Fv F v) b lv n M) (((tupIn (M := M) (n := n) (Fv F v) (L : Set (Fv F v ⊗[F] E))) \ (goodT (M := M) (n := n) (Fv F v) (O : Set (Fv F v ⊗[F] E)) (L : Set (Fv F v ⊗[F] E)) S j)) ∩ gramIn (Fv F v) σ J Y) ≤ ∑ i ∈ I j, (α j i : ℝ≥0∞) * (GlobalTheory.CompanionTheory.SW.coordW (Fv F v) b lv n M) ((tupIn (M := M) (n := n) (Fv F v) (L : Set (Fv F v ⊗[F] E))) ∩ gramIn (Fv F v) σ J (Z i)) := by sorry
