-- Prove2me | Theorems.hex_b1.hex_b3.Thm_PI_KerIso_DetOrdW_comp_integral
-- name    : PI.KerIso.DetOrdW.comp_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:33:24.297836+00:00
-- url     : https://prove2.me/theorems/b1b30957-f7aa-453f-83ca-46c0c2518bc3
-- title:
--   Det Ord W: comp integral
-- statement:
--   The Det Ord W construction uses the comp integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DeterminantKernelOrder/ValNatCastEqOne.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DeterminantKernelOrder/ValNatCastEqOne.lean#L67-L80

import Mathlib
import Definitions.hex_c3.hex_c2.Def_Formalism_PeriodIntegrals_KerIso
import Definitions.hex_e5.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DeterminantKernelOrder_ValNatCastEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open PI PI.KerIso PI.KerIso.DetOrdW
open IsDedekindDomain
variable {K : Type} [Field K] [NumberField K]
variable {E : Type} [Field E] [Algebra K E] {n : Type} [Fintype n]

theorem PI.KerIso.DetOrdW.comp_integral {M : Set E} {p : ℕ} {g g' : (Fin 4 → E) ≃ₗ[K] (Fin 4 × n → K)}
    (hg : AtP M g p) (hg' : AtP M g' p) (v : Fin 4 × n → K)
    (hv : ∀ w, v w ∈ (algebraMap (𝓞 K) K).range) :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∀ w, (s : K) * g' (g.symm v) w ∈ (algebraMap (𝓞 K) K).range := by sorry
