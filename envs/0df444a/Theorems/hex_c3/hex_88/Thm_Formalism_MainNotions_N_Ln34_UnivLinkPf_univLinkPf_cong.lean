-- Prove2me | Theorems.hex_c3.hex_88.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_cong
-- name    : Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_cong
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:20:38.959724+00:00
-- url     : https://prove2.me/theorems/c3887aa8-c471-4bd8-91c7-6e81b8b24b07
-- title:
--   Univ Link Pf: univ Link Pf cong
-- statement:
--   The Univ Link Pf construction uses the univ Link Pf cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfB.lean#L39-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfB.lean#L39-L109

import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
import Definitions.hex_d9.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_cong {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {π' Eπ : LetA O n} {h' M σ κ y₁ S : ℕ} {c : ZMod n}
    {up : (K →ₐ[Qp] LL) → Bool} {b : (K →ₐ[Qp] LL) → ℕ}
    {α : FrA W π' Eπ h' M c} {β : FrB W π' Eπ h' M c}
    (hβα : ∀ y hy x hx, β T₂ ⟨y, hy⟩ = mkLA W T₂ π' Eπ h' M c x hx →
      α T₂ ⟨x, hx⟩ = mkP W T₂ π' Eπ h' M c (((PD.p : ℕ) : O) ^ (2 * σ) • y)
        ((LamPS W T₂ Eπ h' c).smul_mem _ hy))
    (hMF : ModelF W T₂ Pt π' Eπ h' M c α β) (hM : 1 ≤ M)
    (u : O) (hu : u * piOm1 W c S h' up b = ((PD.p : ℕ) : O) ^ κ)
    (hU3 : ThirdPropositionSlot W F Pt π' Eπ h' M S up b c y₁ α)
    (Lr : Submodule O (LcQ W T₂ π' c)) {k : ℕ} (ell : Fin k → W.DD T₂)
    (hell : ∀ j, ell j ∈ NcS W T₂ (c - 1))
    (hFil : ∀ j τ, Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c → up τ = true → ell j ∈ FilL W T₂ Pt c τ (b τ))
    {r : ℕ} (xb : Fin r → ↥(InvL W T₂ Pt π' Eπ h' c Lr))
    (hxb : ∀ x : ↥(InvL W T₂ Pt π' Eπ h' c Lr), ∃ o : Fin r → O,
      (x : LA W T₂ π' c) - ∑ i, o i • (xb i : LA W T₂ π' c) ∈ piNL W T₂ Pt π' Eπ h' c 1)
    (hxbL : ∀ i, (xb i : LA W T₂ π' c) ∈ LamLA W T₂ π' Eπ h' c ⊤)
    (Yb : Fin r → ↥(LamPS W T₂ Eπ h' c))
    (hYb : ∀ i, α T₂ ⟨xb i, hxbL i⟩ = Submodule.Quotient.mk (Yb i))
    (w : W.DD T₂) (hw : w ∈ InvS W T₂ π' Eπ h' 1 c)
    (hU1w : ∃ (f : Fin k → W.EE) (x : LA W T₂ π' c)
      (hx : x ∈ LamLA W T₂ π' Eπ h' c ⊤) (xr : LA W T₂ π' c),
      (∀ j, IsCoord W Pt π' Eπ h' S up b c (f j)) ∧
      (∀ j, f j ⊗ₜ mkL W T₂ π' c (ell j) (hell j) ∈ InvL W T₂ Pt π' Eπ h' c ⊤) ∧
      xr ∈ InvL W T₂ Pt π' Eπ h' c Lr ∧
      β T₂ ⟨piOm1 W c S h' up b • w, (LamPS W T₂ Eπ h' c).smul_mem _ (Submodule.mem_inf.mp hw).1⟩ =
        mkLA W T₂ π' Eπ h' M c x hx ∧
      x - ∑ j, f j ⊗ₜ mkL W T₂ π' c (ell j) (hell j) - xr ∈ piNL W T₂ Pt π' Eπ h' c 1) :
    ∃ w₁ ∈ InvS W T₁ π' Eπ h' 1 c, ∃ o : Fin r → O,
      ((PD.p : ℕ) : O) ^ (2 * σ + κ + y₁) • w - W.map F w₁ - ∑ i, o i • (Yb i : W.DD T₂) ∈
        PiNS W T₂ π' 1 := by sorry
