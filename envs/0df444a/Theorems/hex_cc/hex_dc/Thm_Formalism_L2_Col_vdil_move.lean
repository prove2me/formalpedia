-- Prove2me | Theorems.hex_cc.hex_dc.Thm_Formalism_L2_Col_vdil_move
-- name    : Formalism.L2.Col.vdil_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:44:35.769052+00:00
-- url     : https://prove2.me/theorems/ccdc4390-0890-5d22-98ed-5bafb068d11b
-- title:
--   Col: vdil move
-- statement:
--   The Col construction uses the vdil move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L284-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValDil.lean#L284-L300

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) {π : 𝓞 E} (h : BasePi ST π)
  (v : HeightOneSpectrum (𝓞 F))
variable (H : Subgroup (GLG E n SG))
include h

theorem Formalism.L2.Col.vdil_move (hS : DecoPtSurj hc n ST SG) (c₀ : DiaG E ST) (P : ST) (hov : IsOver v P.1) (hG : v ∉ plUnder F SG) (k : ℤ)
    (c : DiaG E ST) (hcP : ((c P : (𝓞 E ⧸ P.1.asIdeal)ˣ) : 𝓞 E ⧸ P.1.asIdeal) = (k : 𝓞 E ⧸ P.1.asIdeal))
    (hcne : ∀ P' : ST, P' ≠ P → c P' = 1) (d d' : DecoSet E n ST SG) (g₀ : UF E n × H) (hg₀ : g₀ • d' = d.dia c) (δ : UAd hc n)
    (h1 : ∀ v', v' ≠ v → bc (prV (E := E) v') (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1)
    (hL : bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ stabGL (Formalism.L2.Herm.locL v (baseLb E n ST)))
    (hD : bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ stabGL (baseDualV hc n ST v))
    (hf : ∀ z : baseDualV hc n ST v, k • fLoc hc n ST v
      ⟨(bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).1 *ᵥ z.1, (hD z.1).1 z.2⟩ = fLoc hc n ST v z) :
    ∃ (γ : URat hc n) (κ : levU hc n ST SG H), ratHom hc n γ = g₀.1 ∧ levRed hc n ST SG H κ = g₀.2 ∧
      ((ptOfD hc n ST SG c₀ d * δ : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        bc (iA F E) (γ : GL (Fin n) E) * (ptOfD hc n ST SG c₀ d' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *
          (κ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ := by sorry
