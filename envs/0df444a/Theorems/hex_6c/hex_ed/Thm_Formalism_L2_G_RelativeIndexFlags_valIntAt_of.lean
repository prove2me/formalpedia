-- Prove2me | Theorems.hex_6c.hex_ed.Thm_Formalism_L2_G_RelativeIndexFlags_valIntAt_of
-- name    : Formalism.L2.G.RelativeIndexFlags.valIntAt_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:47:20.892697+00:00
-- url     : https://prove2.me/theorems/6cedc005-0b82-561f-9595-ac758e136332
-- title:
--   Relative Index Flags: val Int At of
-- statement:
--   The Relative Index Flags construction uses the val Int At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/IntSpanGSmul.lean#L62-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/IntSpanGSmul.lean#L62-L117

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c1.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_IntSpanGSmul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
  {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ}
  {G : GAtP p} {e : LL →+* G.Kf} {A : LocAt F E n G} {pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau}
  {V cls : Type} [AddCommGroup V] [Module LL V] {embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ)}
  {yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F)}

theorem Formalism.L2.G.RelativeIndexFlags.valIntAt_of (hcore : WeylLatticeDescent) (hfrac : IsFractionRing G.O G.Kf)
    (tE : Tau → E →+* LL) (htE : ∀ τ x, embLL (tE τ x) = emb τ x)
    (R0 : Subring LL) (hR0 : ∀ x, x ∈ R0 ↔ e x ∈ Set.range (algebraMap G.O G.Kf))
    (lam : Tau → DomWeight n) (hw : WtTie G.P A.rk pos lam)
    (hex : ValEx S emb embLL G A pos embV yc)
    (Bas : cls → GL (Fin n) E → Prop) (hBex : ∀ c, ∃ B', Bas c B')
    (hlat : ∀ (i : G.comp) (L : G.P.Tup) (c : cls) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (γ : GL (Fin n) E) (κ : S.U),
      (∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))) →
      γ ∈ UJ (σ : E →+* E) J → A.IsPt i g (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * (yc c).1 * κ.1) →
      ∀ B', Bas c B' → ∀ v (s : Fin (G.P.n' v)), extO G.O (G.P.ι v) (G.P.σ v) s.val (L v) =
        colSpan G.O ((nAt G.P A.rk pos (fun τ => bc (tE τ) (A.B⁻¹ * γ * B')) v s).map e))
    (hchi : ∀ κ : S.U, ∃ r ∈ R0, r⁻¹ ∈ R0 ∧ embLL r = (S.chi κ : ℂ)) :
    ValIntAt S emb embLL G e A pos embV yc (fun x c => ∀ B', Bas c B' → ∃ P ∈ IntSpanG embLL R0 lam,
      ∀ z, embV x c z = fnOf _ (shiftOf lam) (atInf emb ((B'⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) P z) := by sorry
