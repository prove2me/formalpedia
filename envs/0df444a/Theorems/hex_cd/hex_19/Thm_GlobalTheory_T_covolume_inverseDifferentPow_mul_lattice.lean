-- Prove2me | Theorems.hex_cd.hex_19.Thm_GlobalTheory_T_covolume_inverseDifferentPow_mul_lattice
-- name    : GlobalTheory.T.covolume_inverseDifferentPow_mul_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:34:03.920224+00:00
-- url     : https://prove2.me/theorems/cd19789b-a8ec-44a6-ae3c-a057ee7b5361
-- title:
--   T: covolume inverse Different Pow mul lattice
-- statement:
--   The T construction uses the covolume inverse Different Pow mul lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeInverseDifferentPowMulLatticeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeInverseDifferentPowMulLatticeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_66.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.covolume_inverseDifferentPow_mul_lattice : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → Algebra.FormallyUnramified (𝓞 F) (𝓞 E) → ∀ (t t' : ℕ) (c : ℝ), 0 < c → HasDom volume (ideLat (dInv E t * dInv E t') c : Set (InfinitePlace E → ℂ)) (ENNReal.ofReal ((2⁻¹ : ℝ) ^ Fintype.card (InfinitePlace E) * |(NumberField.discr F : ℝ)| ^ (1 - 2 * (t : ℝ) - 2 * (t' : ℝ)) * c ^ (2 * Fintype.card (InfinitePlace E)))) := by sorry
