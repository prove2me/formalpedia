-- Prove2me | Theorems.hex_af.hex_c1.Thm_GlobalTheory_Doubling_apply_siegelQ_mul
-- name    : GlobalTheory.Doubling.apply_siegelQ_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:07:10.375965+00:00
-- url     : https://prove2.me/theorems/afc1363c-963a-54d2-bf2f-b5b2eb42e9b2
-- title:
--   Doubling: apply siegel Q mul
-- statement:
--   The Doubling construction uses the apply siegel Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L392-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L392-L394

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable (a : GL (Fin V.rank) (AE D))

theorem GlobalTheory.Doubling.apply_siegelQ_mul {μ : (AE D)ˣ →* Circle} (hμ : IsHeckeChar D μ) {s : ℂ} {Φ : GA D (dblSp V) → ℂ}
    (hΦ : Φ ∈ degPS V a μ s) {γ : GA D (dblSp V)} (hγ : γ ∈ siegelQ V) (g : GA D (dblSp V)) : Φ (γ * g) = Φ g := by sorry
