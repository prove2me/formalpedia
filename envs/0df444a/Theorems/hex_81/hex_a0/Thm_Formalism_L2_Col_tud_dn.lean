-- Prove2me | Theorems.hex_81.hex_a0.Thm_Formalism_L2_Col_tud_dn
-- name    : Formalism.L2.Col.tud_dn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:49:58.241807+00:00
-- url     : https://prove2.me/theorems/81a00728-5484-5625-a23d-68af07e5713c
-- title:
--   Col: tud dn
-- statement:
--   The Col construction uses the tud dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L173-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L173-L212

import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ) (c₀ : DiaG X.E (Pr.vT u)) (hS : DecoPtSurj hc (R.N i) (Pr.vT u) Pr.vGs)
set_option maxHeartbeats 1000000

theorem Formalism.L2.Col.tud_dn (Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L)
    (eY : FrS X σ₀ (R.N i) ≃ Frames (gramC Q.J Q.emb)) (hW : ∀ s, (eY s).1 = s.1) (P : Pr.vT u) (c : StCl W Λ u i)
    (g : Module.Dual (𝓞 X.E ⧸ P.1.asIdeal) ((tudR W Λ u i c).lk P)) (hg : g ≠ 0) :
    ∃ (γ : UJ (hc.sig : X.E →+* X.E) Q.J) (η : UPts hc.sig Q.J (FiniteAdeleRing (𝓞 X.F) X.F))
      (κ : (tudK W Λ hc hX hPr σ₀ u i c₀ hS Q).lev.U),
      (∀ v', v' ≠ (tieEV hc hX hPr u P).1 → bc (prV (E := X.E) v') η.1 = 1) ∧
      bc (inclE (F := X.F) (FiniteAdeleRing (𝓞 X.F) X.F)) γ.1 *
          ((tudK W Λ hc hX hPr σ₀ u i c₀ hS Q).y (tudDn W Λ u i P c g)).1 =
        ((tudK W Λ hc hX hPr σ₀ u i c₀ hS Q).y c).1 * η.1 * κ.1 ∧
      Formalism.HermitianLatticesTheory.localization₂ (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal))
                (Formalism.L2.Forms.mulLat γ.1.1 (dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tudDn W Λ u i P c g)))) =
        Formalism.HermitianLatticesTheory.localization₂ (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal)) (Q.lat c) ∧
      (∀ (x : ↥(dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat (tudDn W Λ u i P c g))))
        (hx : γ.1.1 *ᵥ x.1 ∈ Q.lat c ⊔ RingHom.ker (Ideal.Quotient.mk P.1.asIdeal) • dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)),
        (tudR W Λ u i (tudDn W Λ u i P c g)).fv P (tiePr hc hPr σ₀ u (tudR W Λ u i) Q P (tudDn W Λ u i P c g) x) =
          g (tiePrk hc hPr σ₀ u (tudR W Λ u i) Q P c (RingHom.ker (Ideal.Quotient.mk P.1.asIdeal)) Ideal.mk_ker ⟨_, hx⟩)) ∧
      ∀ (h : FrS X σ₀ (R.N i) → ℂ) s s', IsTr (atInf Q.emb γ.1.1) (eY s') (eY s) →
        (stepEv W Λ σ₀ hσ u i).trPt ((tudR W Λ u i c).dnL P g) h s =
          ((((tudK W Λ hc hX hPr σ₀ u i c₀ hS Q).lev.chi κ)⁻¹ : ℂˣ) : ℂ) * h s' := by sorry
