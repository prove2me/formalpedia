-- Prove2me | Theorems.hex_a5.hex_15.Thm_CMEulFib_fibreShape_of
-- name    : CMEulFib.fibreShape_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:27:30.565566+00:00
-- url     : https://prove2.me/theorems/a51574c7-c88a-43d7-8825-31ba133949df
-- title:
--   CMEul Fib: fibre Shape of
-- statement:
--   The CMEul Fib construction uses the fibre Shape of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMEulerProducts/FibreShapeOf.lean#L69-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CMEulerProducts/FibreShapeOf.lean#L69-L172

import Mathlib
import Definitions.hex_c1.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_StepRegroup
import Definitions.hex_45.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMDegreeEquality_FinrankEqTwo
import Definitions.hex_3e.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_FibreShapeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open CMEulFib
open Formalism.L2.SG.MassRatio Formalism.HermitianLatticesTheory

theorem CMEulFib.fibreShape_of (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] (hFE : IsCMPair F E) (σ : 𝓞 E ≃+* 𝓞 E)
    (hinv : ∀ x : 𝓞 E, σ (σ x) = x)
    (hconj : ∀ P : Ideal (𝓞 E), conjIdeal (K := E) P = P.map σ)
    (hrange : ∀ x : 𝓞 E, σ x = x ↔ x ∈ Set.range (algebraMap (𝓞 F) (𝓞 E)))
    (hunr : ∀ P : Ideal (𝓞 E), P.IsMaximal → ∃ θ : 𝓞 E, θ - σ θ ∉ P)
    (v : Ideal (𝓞 F)) (hv : v.IsMaximal) : CMEul.FibreShape F E v := by sorry
