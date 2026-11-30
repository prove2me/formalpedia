-- Prove2me | Theorems.hex_4f.hex_4c.Thm_P2M_PI_OmLocU_fibU__of_hens_7bf118a26f62
-- name    : P2M_PI_OmLocU_fibU__of_hens_7bf118a26f62
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:54.116416+00:00
-- url     : https://prove2.me/theorems/4f4c7045-6b7f-5750-8a09-92db48e201d4
-- title:
--   P2 M PI Om Loc U fib U  of hens 7bf118a26f62: P2 M PI Om Loc U fib U  of hens 7bf118a26f62
-- statement:
--   The P2 M PI Om Loc U fib U  of hens 7bf118a26f62 construction uses the P2 M PI Om Loc U fib U  of hens 7bf118a26f62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/FibTop.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/FibTop.lean#L37-L39

import Mathlib
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Definitions.hex_83.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUniformizerHermitianIdeal
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_3f.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_FibTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmLocU_fibU__of_hens_7bf118a26f62 (a : ℕ) (Y : TupV (E := E) v n a) (hHe : FibHens σ J ψ v Λ a Y) :
    FibU' σ J ψ v Λ a Y := by sorry

alias «PI».«OmLocU».«fibU'_of_hens» := P2M_PI_OmLocU_fibU__of_hens_7bf118a26f62
