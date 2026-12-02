-- Prove2me | Theorems.hex_96.hex_9d.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_mix_local
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.mix_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:42:43.252664+00:00
-- url     : https://prove2.me/theorems/969d5a2a-d784-4b8b-83eb-ac47d15fa410
-- title:
--   Level Expansions: mix local
-- statement:
--   The Level Expansions construction uses the mix local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/MixLocal.lean#L33-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/MixLocal.lean#L33-L336

import Definitions.hex_65.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_TmulMkLMemInvLOfValAtMemFilC
import Definitions.hex_12.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_MixLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation TensorProduct
open Formalism.MainNotions.ElementDenominator PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.mix_local [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] [Fact PD.p.Prime]
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    {Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop} {s' : ℕ} {π' : LetA O n} {E : ZMod n → Polynomial O}
    {h' M σ S η ρ yc : ℕ} {c : ZMod n} {up : (K →ₐ[Qp] LL) → Bool} {b : (K →ₐ[Qp] LL) → ℕ}
    {α : FrA W π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c} {β : FrB W π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c}
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 2 s' π' E) (hs : 2 * s' = PD.p - 1) (hs1 : 1 ≤ s')
    (hprim : ∀ τ ζ, Pt c ζ τ → IsPrimitiveRoot ζ PD.p)
    (hzO : ∀ ζ : LL, IsPrimitiveRoot ζ PD.p → ∃ z : O, algebraMap O LL z = ζ)
    (hΓ : ∀ τ ζ, Pt c ζ τ → ∃ u : LL, u ≠ 0 ∧
      ∀ a, W.lev c ζ (W.γA W.gamK a) = rescale u (W.lev c ζ a))
    (hPt : ∀ τ ζ, Pt c ζ τ → Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c)
    (hcard : ∀ τ τ' τ'', Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ c → Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ' c →
      Formalism.MainNotions.DeltaInvariantLattices.OverLetter W τ'' c → τ ≠ τ' → τ'' = τ ∨ τ'' = τ')
    (hun : ∀ m : ℕ, ¬ PD.p ∣ m → IsUnit (m : O))
    (hc1 : IsCrys PD T₁.ρ) (hc2 : IsCrys PD T₂.ρ)
    (hd1 : ∀ τ, JumpsInV PD T₁.ρ τ (deep (up τ) (b τ) S ∪ Set.Icc (-(η : ℤ)) η))
    (hd2 : ∀ τ, JumpsInV PD T₂.ρ τ (deep (up τ) (b τ) S ∪ Set.Icc (-(η : ℤ)) η))
    (hηb : ∀ τ, η < b τ) (hbS : ∀ τ, b τ + S ≤ h') (hh : 1 ≤ h')
    (hfr : IsFrame W Pt π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M σ c α β)
    (hMF1 : ModelF W T₁ Pt π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c α β)
    (hMF2 : ModelF W T₂ Pt π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c α β) (hM : 1 ≤ M)
    (V₁ : ValH W T₁ Pt π' c) (V₂ : ValH W T₂ Pt π' c) (hW : WKill W F ρ)
    (hNL : NinLam W T₁ (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h') (hG1 : GamPi W T₁ π') (hG2 : GamPi W T₂ π')
    (hyc : ∀ b B : ℕ, b ≤ h' → b ≤ B + 2 * η → B ≤ b →
      b - B + 1 + 2 * padicValNat PD.p (b.choose (B - 1)) ≤ 2 * yc) :
    ThirdPropositionSlot W F Pt π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M S up b c (ρ + max (2 * σ) yc) α := by sorry
