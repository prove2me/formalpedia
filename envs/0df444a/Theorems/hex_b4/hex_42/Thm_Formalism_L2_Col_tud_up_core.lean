-- Prove2me | Theorems.hex_b4.hex_42.Thm_Formalism_L2_Col_tud_up_core
-- name    : Formalism.L2.Col.tud_up_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:04:30.616046+00:00
-- url     : https://prove2.me/theorems/b4424c4a-a39a-5134-bf91-616f2c266371
-- title:
--   Col: tud up core
-- statement:
--   The Col construction uses the tud up core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnB.lean#L40-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnB.lean#L40-L69

import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
open Formalism.L2.DIV (Pl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))

theorem Formalism.L2.Col.tud_up_core (hS : DecoPtSurj hc n ST SG) (c₀ : DiaG E ST) {v : HeightOneSpectrum (𝓞 F)} (d d' : DecoSet E n ST SG)
    (P : ST) (hov : IsOver v P.1) (hP : MoveHyp ST SG P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
    {a : 𝓞 E} (ha : SepElt ST a) (x : d.lv P) (hx : d.fv P x = 1) (g₀ : UF E n × H) (hg₀ : g₀ • d' = d.upL P q x) :
    ∃ (γ : URat hc n) (η : UAd hc n) (κ : levU hc n ST SG H), ratHom hc n γ = g₀.1 ∧ levRed hc n ST SG H κ = g₀.2 ∧
      (∀ v', v' ≠ v → bc (prV (E := E) v') (η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) ∧
      bc (iA F E) (γ : GL (Fin n) E) * (ptOfD hc n ST SG c₀ d' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        (ptOfD hc n ST SG c₀ d : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * η * κ ∧
      localization₂ P.1.asIdeal (Formalism.L2.Forms.mulLat ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) d'.1.L) = localization₂ P.1.asIdeal d.1.Lsh ∧
      (∀ {w : Sp E n} {t : 𝓞 E}, t ∉ P.1.asIdeal → w ∈ d.1.Lsh → modP.rep x - t • w ∈ P.1.asIdeal • d.1.N →
        localization₂ P.1.asIdeal (Formalism.L2.Forms.mulLat ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) d'.1.Lsh) =
          localization₂ P.1.asIdeal (d.1.Lsh ⊔ Submodule.span (𝓞 E) {(algebraMap (𝓞 E) E q)⁻¹ • w})) ∧
      ∀ y ∈ d'.1.Lsh, d'.1.f P y = d.1.f P (q • (((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ y)) := by sorry
