-- Prove2me | Theorems.hex_8e.hex_6b.Thm_GlobalTheory_AdelicModulus_Row_map_vecMul_unitary
-- name    : GlobalTheory.AdelicModulus.Row.map_vecMul_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:09:42.620053+00:00
-- url     : https://prove2.me/theorems/8e6b021e-c30a-5ac4-aff8-615a917589cd
-- title:
--   Row: map vec Mul unitary
-- statement:
--   The Row construction uses the map vec Mul unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHermNDInvTranspose.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHermNDInvTranspose.lean#L60-L69

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Definitions.hex_d8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHermNDInvTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdelicModulus GlobalTheory.AdelicModulus.Row
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.AdelicModulus.Row.map_vecMul_unitary : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (g : HA (AF F) σ J) (μ : Measure (Fin M → AF F ⊗[F] E)), μ.IsAddHaarMeasure → μ.map (fun x => Matrix.vecMul x ((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E))) = μ := by sorry
