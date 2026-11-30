-- Prove2me | Theorems.hex_56.hex_24.Thm_Formalism_MainNotions_N_Ln34_framepf_hh_nat
-- name    : Formalism.MainNotions.N.Ln34.framepf_hh_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:24:49.898357+00:00
-- url     : https://prove2.me/theorems/56240720-1e48-5c29-b8fd-c96f53ff6246
-- title:
--   Ln34: framepf hh nat
-- statement:
--   The Ln34 construction uses the framepf hh nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L113-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfNat.lean#L113-L132

import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
import Definitions.hex_ab.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_InvLiftPfA
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {T₁ T₂ : LocLat G Qp LL O} (f : LatHom T₁.L T₂.L)
    (hfN : ∀ x ∈ W.N T₁, W.map f x ∈ W.N T₂) (π' : LetA O n) (c : ZMod n)

theorem Formalism.MainNotions.N.Ln34.framepf_hh_nat (M : ℕ) (lσ : O)
    (hinj : ∀ x ∈ PiNS W T₂ π' 1, W.γD T₂ W.gam x - x ∈ PiNS W T₂ π' M → x ∈ PiNS W T₂ π' M)
    (hh₁ : LcQ W T₁ π' c →ₗ[O] W.DD T₁) (hh₂ : LcQ W T₂ π' c →ₗ[O] W.DD T₂)
    (hγ₁ : ∀ ℓ, W.γD T₁ W.gam (hh₁ ℓ) - hh₁ ℓ ∈ PiNS W T₁ π' M)
    (hγ₂ : ∀ ℓ, W.γD T₂ W.gam (hh₂ ℓ) - hh₂ ℓ ∈ PiNS W T₂ π' M)
    (hm₁ : ∀ z hz, hh₁ (mkL W T₁ π' c z hz) - lσ • z ∈ PiNS W T₁ π' 1)
    (hm₂ : ∀ z hz, hh₂ (mkL W T₂ π' c z hz) - lσ • z ∈ PiNS W T₂ π' 1) (ℓ : LcQ W T₁ π' c) :
    hh₂ (framepf_Lmap f hfN π' c ℓ) - W.map f (hh₁ ℓ) ∈ PiNS W T₂ π' M := by sorry
