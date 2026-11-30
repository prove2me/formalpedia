-- Prove2me | Theorems.hex_d4.hex_8b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_Pf_skew
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.Pf_skew
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:26:11.884906+00:00
-- url     : https://prove2.me/theorems/d48b5764-4d9e-589e-b129-3d5958e870f4
-- title:
--   Phi CMin: Pf skew
-- statement:
--   The Phi CMin construction uses the Pf skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinB.lean#L209-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/PhiCMinB.lean#L209-L216

import Definitions.hex_b6.hex_3b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinA
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_44.hex_f6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y]
variable {cj : E → E} (hcj : ∀ (φ : E →+* ℂ) (z : E), φ (cj z) = star (φ z))
include hcj
omit hcj

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.Pf_skew (θ : 𝓞 E) (hθ : ∀ σ : E →+* ℂ, star (σ (θ : E)) = -σ (θ : E))
    (η ζ : Y →ₗ[ℤ] ℝ) (a c : Y) :
    Pf E (η ∘ₗ smulZ θ) ζ a c = -Pf E η (ζ ∘ₗ smulZ θ) a c := by sorry
