-- Prove2me | Theorems.hex_a2.hex_5a.Thm_UpperTheory_N_TwistK_tbe_of
-- name    : UpperTheory.N.TwistK.tbe_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:32:59.036696+00:00
-- url     : https://prove2.me/theorems/a25abd35-215d-5a65-a112-14b377182a97
-- title:
--   Twist K: tbe of
-- statement:
--   The Twist K construction uses the tbe of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwistK.lean#L20-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwistK.lean#L20-L74

import Mathlib
import Definitions.hex_cd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightGoodReductionAtPrime
import Definitions.hex_50.hex_a8.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistDef
import Definitions.hex_e0.hex_73.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistK
import Theorems.hex_34.hex_37.Thm_GlobalTheory_TwistTors_tbe_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct GlobalTheory.TwistTors
open UpperTheory UpperTheory.N UpperTheory.N.TwistK
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]

theorem UpperTheory.N.TwistK.tbe_of (PD : PeriodData G Qp K₀ K B BdR) (I : Subgroup G) [TopologicalSpace Qp] [CompactSpace G] [IsTopologicalGroup G]
    [IsTopologicalRing LL] (hO : GoodO (Qp := Qp) LL O)
    (hfin : ∀ n : ℕ, Finite (O ⧸ Ideal.span {((PD.p : ℕ) : O) ^ n}))
    (hp : ((PD.p : ℕ) : O) ≠ 0)
    (h5 : TateFilteredInvariants PD) (h7 : fontCore PD) (hbk : bkADim PD)
    (heul : ∀ (r : ℕ) (M : Type) [AddCommGroup M] [Finite M] (a : G → M →+ M), (∀ m, a 1 m = m) →
      (∀ g h m, a (g * h) m = a g (a h m)) → (∀ m : M, PD.p ^ r • m = 0) →
      (∀ m, IsLocallyConstant fun g => a g m) →
      {c : G → M | IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + a g (c h)}.Finite ∧
      {c : G → M | IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + a g (c h)}.ncard ≤
        Nat.card M ^ (Module.finrank Qp K + 2))
    (hchi : ∀ e : ℕ, 0 < e → ∃ g : G, (PD.χ g : Qp) ^ e ≠ 1)
    (φ : G) (hφ : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (δ : G → LL) (hδ : δ ∈ finiteCocycles PD (1 : Representation LL G LL))
    (hδI : ∀ g ∈ I, δ g = 0) (hδ0 : δ ≠ 0) : TBe PD LL O I := by sorry
