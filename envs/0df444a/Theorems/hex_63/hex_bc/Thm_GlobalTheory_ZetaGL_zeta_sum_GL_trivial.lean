-- Prove2me | Theorems.hex_63.hex_bc.Thm_GlobalTheory_ZetaGL_zeta_sum_GL_trivial
-- name    : GlobalTheory.ZetaGL.zeta_sum_GL_trivial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:54:13.402374+00:00
-- url     : https://prove2.me/theorems/63bce83b-d773-5fb0-a0c0-bcb353e97023
-- title:
--   Zeta GL: zeta sum GL trivial
-- statement:
--   The Zeta GL construction uses the zeta sum GL trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalUnramifiedIntegralValue.lean#L16-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalUnramifiedIntegralValue.lean#L16-L96

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZetaSumGLComplex
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsParamVecOne
import Definitions.hex_8e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedZetaSumGLCosets
import Definitions.hex_a9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalUnramifiedIntegralValue
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
open GlobalTheory GlobalTheory.ZetaGL

theorem GlobalTheory.ZetaGL.zeta_sum_GL_trivial : ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (s : ℂ), (n : ℝ) / 2 < s.re → ∀ (z : ℂˣ) (φ : GL (Fin n) (Fv F v) → ℂ), ‖(z : ℂ)‖ = 1 →
    (∀ (ϖ : (Fv F v)ˣ), IsUnifV F v ϖ.1 → ∀ (e : Fin n → ℤ) (T : GL (Fin n) (Fv F v)), T.1 = Matrix.diagonal (fun i => ϖ.1 ^ e i) → ∀ k₁ ∈ KGL v n, ∀ k₂ ∈ KGL v n, φ (k₁ * T * k₂) = (z : ℂ) ^ (∑ i, e i) * (qV F v : ℂ) ^ (-((n : ℂ) / 2 + s) * ((∑ i, |e i| : ℤ) : ℂ))) →
    (∀ g, ∀ k ∈ KGL v n, φ (g * k) = φ g) ∧
    HasSum (fun a : GL (Fin n) (Fv F v) ⧸ KGL v n => φ a.out)
      ((∏ j ∈ Finset.range n, (1 - (z : ℂ) * (qV F v : ℂ) ^ (-(s + (n : ℂ) / 2 - (j : ℂ))))⁻¹ * (1 - (z : ℂ)⁻¹ * (qV F v : ℂ) ^ (-(s + (n : ℂ) / 2 - (j : ℂ))))⁻¹) *
        ∏ j ∈ Finset.Icc 1 n, (1 - (qV F v : ℂ) ^ (-(2 * s + (j : ℂ))))) := by sorry
