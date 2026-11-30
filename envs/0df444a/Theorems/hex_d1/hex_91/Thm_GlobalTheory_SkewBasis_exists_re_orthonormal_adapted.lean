-- Prove2me | Theorems.hex_d1.hex_91.Thm_GlobalTheory_SkewBasis_exists_re_orthonormal_adapted
-- name    : GlobalTheory.SkewBasis.exists_re_orthonormal_adapted
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:58:54.374397+00:00
-- url     : https://prove2.me/theorems/d191bd4a-0222-5be7-a7f3-e88f74f79697
-- title:
--   Skew Basis: exists re orthonormal adapted
-- statement:
--   The Skew Basis construction uses the exists re orthonormal adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewOrthonormalBasisAdaptedFiltration.lean#L126-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewOrthonormalBasisAdaptedFiltration.lean#L126-L176

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Definitions.hex_03.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.SkewBasis

theorem GlobalTheory.SkewBasis.exists_re_orthonormal_adapted {n d m : ℕ} (P : ℕ → Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (deg : Fin d → ℕ) (hP : ∀ c, P (c + 1) ≤ P c) (hm : P m = ⊥)
    (hd : ∀ c, Module.finrank ℝ (P c) =
      Module.finrank ℝ (P (c + 1)) + Fintype.card {i : Fin d // deg i = c}) :
    ∃ b : Fin d → Matrix (Fin n) (Fin n) ℂ,
      (∀ i k, ((b i * (b k)ᴴ).trace).re = if i = k then 1 else 0) ∧
      ∀ c, P c = Submodule.span ℝ (b '' {i | c ≤ deg i}) := by sorry
