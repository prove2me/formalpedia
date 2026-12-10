-- Prove2me | Theorems.hex_d8.hex_87.Thm_GRHReadable_New_Selmer_exists_stickelbergerSystem_ellVal_ratio_le
-- name    : GRHReadable.New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:12:01.96461+00:00
-- url     : https://prove2.me/theorems/d88722af-f8f5-552d-88c9-0cedc8f2d6b2
-- title:
--   GRHReadable.New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.GRHReadable.New.AlgHeckeChar.GRHReadable.New.AutChar.GRHReadable.New.AutChar.HasWeight.GRHReadable.New.Data.GRHReadable.New.HeckeChar.GRHReadable.New.WeilData.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.Data _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.AutChar.HasWeight _root_.Unitary`, `open scoped _root_.NumberField`):
--
--   ```lean
--   lemma exists_stickelbergerSystem_ellVal_ratio_le {w : FinPlace D.E} (hw : D.IsChosen w)
--       (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
--       ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator,
--         ∀ ξ : D.Twist, IsAuxiliary (badPlaces D ℓ) ξ.Q →
--           IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar → ∀ c : ENNReal,
--           ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + c →
--           ellVal (ιℓ (p.ratio ξ δ)) ≤ 4 * ellVal (w.q - 1 : PadicAlgCl ℓ) + c
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.ThePrime`, `GRHReadable.New.intQpBar` and `GRHReadable.New.FinPlace.q` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.inertiaGroup` and `GRHReadable.New.instIsAlgClosureΩOfCharZero` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.placeOver`, `GRHReadable.New.EmbeddedNumberField` and `GRHReadable.New.FinPlace.isPlaceOver_placeOver` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.ellVal` and `GRHReadable.New.placesDividing` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.IsPlaceOver.tameGenerator` (definitions bundle `GRHReadableT075` of this split); `GRHReadable.New.IsAuxiliary` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.IsFromU1` (definitions bundle `GRHReadableT088` of this split); `GRHReadable.New.Selmer.StickelbergerSystem`, `GRHReadable.New.Selmer.groupRingEval` and `GRHReadable.New.Selmer.StickelbergerSystem.β` (definitions bundle `GRHReadableT125` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.IsChosen` and `GRHReadable.New.Data.TameChar` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.CriticalPair` and `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Selmer.AbsGal`, `GRHReadable.New.Selmer.badPlaces`, `GRHReadable.New.Selmer.instCMFieldWithRoot5040E`, `GRHReadable.New.Data.CriticalPair.IsRamified` and `GRHReadable.New.Data.CriticalPair.ratio` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.TameChar.invAvatar` (definitions bundle `GRHReadableT170` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_1f.hex_b2.Def_GRHReadableT125
import Definitions.hex_91.hex_dd.Def_GRHReadableT170

section

attribute [-instance] _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.AutChar.HasWeight end GRHReadable.New.AutChar.HasWeight
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.GRHReadable.New _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.HeckeChar _root_.GRHReadable.New.Data _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.AutChar.HasWeight _root_.Unitary
open scoped _root_.NumberField

namespace New.Selmer

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

lemma exists_stickelbergerSystem_ellVal_ratio_le {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E ℓ) {p : D.CriticalPair} (hp : p.IsRamified) (δ : ℤˣ) :
    ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator,
      ∀ ξ : D.Twist, IsAuxiliary (badPlaces D ℓ) ξ.Q →
        IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar → ∀ c : ENNReal,
        ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + c →
        ellVal (ιℓ (p.ratio ξ δ)) ≤ 4 * ellVal (w.q - 1 : PadicAlgCl ℓ) + c := by
  sorry

end New.Selmer
end GRHReadable
end
