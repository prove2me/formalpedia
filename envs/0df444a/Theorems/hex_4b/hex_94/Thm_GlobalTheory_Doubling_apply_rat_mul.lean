-- Prove2me | Theorems.hex_4b.hex_94.Thm_GlobalTheory_Doubling_apply_rat_mul
-- name    : GlobalTheory.Doubling.apply_rat_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:08.870779+00:00
-- url     : https://prove2.me/theorems/4b94db66-72c1-589d-8d0f-e0a63ae2a9c2
-- title:
--   Doubling: apply rat mul
-- statement:
--   The Doubling construction uses the apply rat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L192-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/T2SpaceAdeleRing.lean#L192-L197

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
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}

theorem GlobalTheory.Doubling.apply_rat_mul {μ : (AF F ⊗[F] E)ˣ →* Circle} (hμ : ∀ x : Eˣ, μ (Units.map (inclR (F := F) (AF F)).toMonoidHom x) = 1)
    {s : ℂ} {Φ : GAd σ Q → ℂ} (hΦ : Φ ∈ degPSAd σ Q L a μ s) {γ : GAd σ Q} (hγ : γ ∈ siegelH _ σ Q)
    (hγ' : γ ∈ AdelicU.ratPts σ Q) (g : GAd σ Q) : Φ (γ * g) = Φ g := by sorry
