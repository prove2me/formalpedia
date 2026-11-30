-- Prove2me | Theorems.hex_96.hex_57.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_fam_exp
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.fam_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:45:46.891133+00:00
-- url     : https://prove2.me/theorems/96573bf6-8e69-5d6a-9877-22c7a7a3daa1
-- title:
--   Local Length Bound: fam exp
-- statement:
--   The Local Length Bound construction uses the fam exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/LevNOsmul.lean#L41-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/LevNOsmul.lean#L41-L83

import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_6d.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PchainDN
import Definitions.hex_cc.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_NDlCoords
import Definitions.hex_a4.hex_02.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevNOsmul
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.fam_exp [IsDomain O] {A : Type} [AddCommGroup A] [Module O A] (hs : W.s = 1)
    (c : ZMod n) (ζ₀ : LL)
    (hLv : ∀ (x : ↥(W.N T)) (k : ℤ), W.levN T c ζ₀ x k ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-k))
    (χ : LL) (hχ0 : χ ≠ 0) (hχ : ∀ i : ℤ, i ≠ 0 → χ ^ i ≠ 1)
    (hγN : ∀ (x : W.DD T) (hx : x ∈ W.N T) (hγx : W.γ T x ∈ W.N T) (k : ℤ),
      W.levN T c ζ₀ ⟨W.γ T x, hγx⟩ k = χ ^ k • W.levN T c ζ₀ ⟨x, hx⟩ k)
    (hγA : ∀ f : LetA O n, W.lev c ζ₀ (W.γA W.gam f) = PowerSeries.rescale χ (W.lev c ζ₀ f))
    (u₀ : PowerSeries LL) (hu₀ : W.lev c ζ₀ W.q = X * u₀) (hu0 : constantCoeff u₀ ≠ 0)
    (K : ℕ) (w : A →ₗ[O] W.DD T) (hK : ∀ f, W.Q ^ K • w f ∈ W.N T)
    (hγw : ∀ f, W.γ T (w f) - w f ∈ W.N T) :
    ∃ dd : A → ℤ → T.V ⊗[Qp] BdR, (∀ f, ∃ m, LB m (dd f)) ∧
      (∀ f, W.levN T c ζ₀ ⟨W.Q ^ K • w f, hK f⟩ = smulS ((X * u₀) ^ K) (dd f)) ∧
      (∀ f (i : ℤ), i ≠ 0 → dd f i ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 (-i)) ∧
      (∀ f g, dd (f + g) = dd f + dd g) ∧ (∀ (o : O) f, dd (o • f) = algebraMap O LL o • dd f) := by sorry
