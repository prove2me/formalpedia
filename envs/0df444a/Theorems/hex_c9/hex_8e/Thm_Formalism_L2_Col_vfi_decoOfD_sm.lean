-- Prove2me | Theorems.hex_c9.hex_8e.Thm_Formalism_L2_Col_vfi_decoOfD_sm
-- name    : Formalism.L2.Col.vfi_decoOfD_sm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:46:33.58462+00:00
-- url     : https://prove2.me/theorems/c98e3e22-6d87-5f4b-b09e-731072e25313
-- title:
--   Col: vfi deco Of D sm
-- statement:
--   The Col construction uses the vfi deco Of D sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L161-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L161-L170

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {n : ℕ} [NeZero n] {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (hc : CMData X.F X.E) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (lam : X.Tau → DomWeight n) (Lf : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
  (c₀ : DiaG X.E ST) {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 X.F))}
  (L : StepLevel X.F X.E hc.sig (1 : Matrix (Fin n) (Fin n) X.E) T f bad)

theorem Formalism.L2.Col.vfi_decoOfD_sm (γ : URat hc n) (κ : levU hc n ST SG Λ.grp) (x : UAd hc n) :
    decoOfD n ST SG c₀ (bc (iA X.F X.E) (γ : GL (Fin n) X.E) * (x : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) *
        (κ : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F))) =
      ((ratHom hc n γ, levRed hc n ST SG Λ.grp κ⁻¹) : UF X.E n × Λ.grp) •
        decoOfD n ST SG c₀ (x : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) := by sorry
