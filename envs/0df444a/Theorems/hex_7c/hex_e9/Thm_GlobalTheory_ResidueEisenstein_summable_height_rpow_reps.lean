-- Prove2me | Theorems.hex_7c.hex_e9.Thm_GlobalTheory_ResidueEisenstein_summable_height_rpow_reps
-- name    : GlobalTheory.ResidueEisenstein.summable_height_rpow_reps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:59:33.951626+00:00
-- url     : https://prove2.me/theorems/7ce9f03d-c822-511f-8358-5f0efc4c2929
-- title:
--   Residue Eisenstein: summable height rpow reps
-- statement:
--   The Residue Eisenstein construction uses the summable height rpow reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GodementSummableHeightRpowRepresentatives.lean#L12-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GodementSummableHeightRpowRepresentatives.lean#L12-L61

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_d4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableHeightRpowParabolicCosetsStatement
import Definitions.hex_43.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrOfIsotropic
import Definitions.hex_a0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicEisensteinSeriesRationalPointsPermuteTeStatement
import Definitions.hex_16.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GodementSummableHeightRpowRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ResidueEisenstein

theorem GlobalTheory.ResidueEisenstein.summable_height_rpow_reps : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), DataJ σ J X Y L a h → ∀ T, IsRepsJ σ J X T → ∀ (g : GAd σ J) (e : ℝ), ((n : ℝ) - (r + 1)) < e → Summable fun t : T => h (t.1.1 * g) ^ e := by sorry
