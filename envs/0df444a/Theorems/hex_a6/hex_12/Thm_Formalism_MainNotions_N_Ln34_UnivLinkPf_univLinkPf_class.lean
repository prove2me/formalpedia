-- Prove2me | Theorems.hex_a6.hex_12.Thm_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_class
-- name    : Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_class
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:09:03.883249+00:00
-- url     : https://prove2.me/theorems/a6120c69-9461-53d9-9a0c-1661a147e28b
-- title:
--   Univ Link Pf: univ Link Pf class
-- statement:
--   The Univ Link Pf construction uses the univ Link Pf class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfB.lean#L111-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfB.lean#L111-L184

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

theorem Formalism.MainNotions.N.Ln34.UnivLinkPf.univLinkPf_class {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ) (hK : W.ClKNat)
    {π' Eπ : LetA O n} {h' M σ N : ℕ} {c : ZMod n}
    (hR₁ : InvLift W T₁ π' Eπ h' M σ c) (hR₂ : InvLift W T₂ π' Eπ h' M σ c)
    (hC₁ : ClassMap W T₁ π' Eπ h' M c) (hC₂ : ClassMap W T₂ π' Eπ h' M c)
    {r : ℕ} (Yb : Fin r → W.DD T₂) (Ybb : Fin r → W.DD T₂)
    (hYbb : ∀ i, Ybb i ∈ InvS W T₂ π' Eπ h' M c)
    (hYbbR : ∀ i, ((PD.p : ℕ) : O) ^ σ • Yb i - Ybb i ∈ PiNS W T₂ π' 1)
    (Pb : Fin r → ↥(W.wachCocyclesDelta T₂)) (hPb1 : ∀ i, (Pb i : W.DD T₂ × W.DD T₂).1 = Ybb i)
    (hPb2 : ∀ i, (Pb i : W.DD T₂ × W.DD T₂).2 ∈ PiNS W T₂ π' M)
    (pr : ↥(W.wachCocyclesDelta T₂)) (hpr1 : (pr : W.DD T₂ × W.DD T₂).1 ∈ InvS W T₂ π' Eπ h' M c)
    (hpr2 : (pr : W.DD T₂ × W.DD T₂).2 ∈ PiNS W T₂ π' M)
    (w₁ : W.DD T₁) (hw₁ : w₁ ∈ InvS W T₁ π' Eπ h' 1 c) (o : Fin r → O)
    (hrel : ((PD.p : ℕ) : O) ^ N • (pr : W.DD T₂ × W.DD T₂).1 - W.map F w₁ - ∑ i, o i • Yb i ∈
      PiNS W T₂ π' 1) :
    ∃ pr₁ : ↥(W.wachCocyclesDelta T₁), (pr₁ : W.DD T₁ × W.DD T₁).1 ∈ InvS W T₁ π' Eπ h' M c ∧
      (pr₁ : W.DD T₁ × W.DD T₁).2 ∈ PiNS W T₁ π' M ∧
      ((PD.p : ℕ) : O) ^ (σ + N) • W.clK T₂ pr =
        LatHom.H1map F (W.clK T₁ pr₁) + ∑ i, o i • W.clK T₂ (Pb i) := by sorry
