-- Prove2me | Theorems.hex_d8.hex_c2.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevM_cc_lev__pow_c631fd2ea291
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevM_cc_lev__pow_c631fd2ea291
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:39:23.332147+00:00
-- url     : https://prove2.me/theorems/d8c2cf7d-8f4f-5b9d-ba5a-6c68882492ad
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev M cc lev  pow c631fd2ea291: P2 M Formalism Main Notions Unused Slot80 Lev M cc lev  pow c631fd2ea291
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev M cc lev  pow c631fd2ea291 construction uses the P2 M Formalism Main Notions Unused Slot80 Lev M cc lev  pow c631fd2ea291 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelSeriesFirstFactorOrderOne.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelSeriesFirstFactorOrderOne.lean#L35-L48

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevM
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevM_cc_lev__pow_c631fd2ea291 (hlevφ : ∀ (i : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ f : LetA O n,
      W.lev i ζ (W.φA f) = PowerSeries.rescale (PD.p : LL) (W.lev (i - 1) (ζ ^ PD.p) f))
    (s : ℕ) : ∀ (a : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ f : LetA O n,
    PowerSeries.constantCoeff (W.lev a ζ ((W.φA ^ s) f)) =
      PowerSeries.constantCoeff (W.lev (a - (s : ZMod n)) (ζ ^ (PD.p ^ s)) f) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevM».«cc_lev_φpow» := P2M_Formalism_MainNotions_UnusedSlot80_LevM_cc_lev__pow_c631fd2ea291
