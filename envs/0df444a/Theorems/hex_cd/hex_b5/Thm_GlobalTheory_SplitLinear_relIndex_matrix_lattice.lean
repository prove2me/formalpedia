-- Prove2me | Theorems.hex_cd.hex_b5.Thm_GlobalTheory_SplitLinear_relIndex_matrix_lattice
-- name    : GlobalTheory.SplitLinear.relIndex_matrix_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:30:29.873738+00:00
-- url     : https://prove2.me/theorems/cdb53446-b40c-5021-a3fe-dcaaeaeac56b
-- title:
--   Split Linear: rel Index matrix lattice
-- statement:
--   The Split Linear construction uses the rel Index matrix lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexMatrixLattice.lean#L146-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexMatrixLattice.lean#L146-L253

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm

theorem GlobalTheory.SplitLinear.relIndex_matrix_lattice : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : ℕ) (M M' : AddSubgroup (Matrix (Fin b) (Fin a) (Fv F v))), (∀ o ∈ v.adicCompletionIntegers F, ∀ m ∈ M, (o : Fv F v) • m ∈ M) → (∃ N : ℕ, 0 < N ∧ ∀ m ∈ M, ∀ i j, (N : Fv F v) * m i j ∈ v.adicCompletionIntegers F) → (∀ w : Matrix (Fin b) (Fin a) (Fv F v), ∃ N : ℕ, 0 < N ∧ N • w ∈ M) → ∀ (H : Matrix (Fin b) (Fin b) (Fv F v)) (G : Matrix (Fin a) (Fin a) (Fv F v)) (x y : (Fv F v)ˣ), G.det = x → H.det = y → (∀ m ∈ M, H * m * G ∈ M) → (∀ w, w ∈ M' ↔ H * w * G ∈ M) → ((M.relIndex M' : ℕ) : ℝ) = (GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV F v x ^ b * GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV F v y ^ a)⁻¹ := by sorry
