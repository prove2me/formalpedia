-- Prove2me | Theorems.hex_53.hex_04.Thm_GRHReadable_New_Selmer_exists_selmerData_isTorsionLevel
-- name    : GRHReadable.New.Selmer.exists_selmerData_isTorsionLevel
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:29.943112+00:00
-- url     : https://prove2.me/theorems/530412ef-76c7-5cd2-936b-223a17c601ca
-- title:
--   GRHReadable.New.Selmer.exists_selmerData_isTorsionLevel: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.NNReal.GRHReadable.New.CoeffRing.GRHReadable.RingHom.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.Filter _root_.Real`, `open scoped _root_.GRHReadable.NNReal _root_.NNReal _root_.ENNReal`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Finsupp _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing _root_.Subalgebra _root_.GRHReadable.RingHom _root_.RingHom _root_.Real.RingHom`, `open _root_.IsDiscreteValuationRing in`):
--
--   ```lean
--   lemma exists_selmerData_isTorsionLevel {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
--       [PadicIso ℓ] {I : Type} [Finite I] {r : I → Type}
--       [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep ℓ D.E (r i)}
--       (hR : ∀ i : I, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R i))
--       {w : FinPlace D.E} (hw : D.IsChosen w) (hwℓ : w ∈ placesAboveM D \ placesDividing D.E ℓ)
--       {c : ℕ} (hc : c = (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder) :
--       ∃ (O : CoeffRing ℓ) (T : ∀ i : I,
--           SelmerDatum ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator O (r i)),
--         (∀ i : I, IsLatticeIn (R i) (T i).ρ) ∧
--         (∀ i : I, ((T i).places : Set (FinPlace D.E)) = placesDividing D.E ℓ ∪ placesAboveM D) ∧
--         (∀ i : I, (T i).localRelations = crysRelations (T i).ρ) ∧
--         (∀ i : I, O.normLength (T i).β ≤ c) ∧
--         IsTorsionLevel T (c + 2)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.inertiaGroup` and `GRHReadable.New.instIsAlgClosureΩOfCharZero` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.placeOver`, `GRHReadable.New.EmbeddedNumberField` and `GRHReadable.New.FinPlace.isPlaceOver_placeOver` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.CoeffRing` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.placesDividing` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.GalRep` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.IsPlaceOver.tameGenerator` (definitions bundle `GRHReadableT075` of this split); `GRHReadable.New.CoeffRing.normLength` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.Selmer.IsLatticeIn` (definitions bundle `GRHReadableT098` of this split); `GRHReadable.New.Selmer.IsTorsionLevel`, `GRHReadable.New.Selmer.SelmerDatum`, `GRHReadable.New.Selmer.SelmerDatum.localRelations` and `GRHReadable.New.Selmer.SelmerDatum.β` (definitions bundle `GRHReadableT125` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.IsChosen` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.f` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.chosenGroupOrder`, `GRHReadable.New.Selmer.badPlaces`, `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` and `GRHReadable.New.Selmer.placesAboveM` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Selmer.crysRelations` (definitions bundle `GRHReadableT167` of this split); `GRHReadable.New.Selmer.IsMainSummandLike` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Selmer

open _root_.Filter _root_.Real

open scoped _root_.GRHReadable.NNReal _root_.NNReal _root_.ENNReal

section Lemmas

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Finsupp _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing _root_.Subalgebra _root_.GRHReadable.RingHom _root_.RingHom _root_.Real.RingHom

open _root_.IsDiscreteValuationRing in
lemma exists_selmerData_isTorsionLevel {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
    [PadicIso ℓ] {I : Type} [Finite I] {r : I → Type}
    [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep ℓ D.E (r i)}
    (hR : ∀ i : I, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R i))
    {w : FinPlace D.E} (hw : D.IsChosen w) (hwℓ : w ∈ placesAboveM D \ placesDividing D.E ℓ)
    {c : ℕ} (hc : c = (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder) :
    ∃ (O : CoeffRing ℓ) (T : ∀ i : I,
        SelmerDatum ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator O (r i)),
      (∀ i : I, IsLatticeIn (R i) (T i).ρ) ∧
      (∀ i : I, ((T i).places : Set (FinPlace D.E)) = placesDividing D.E ℓ ∪ placesAboveM D) ∧
      (∀ i : I, (T i).localRelations = crysRelations (T i).ρ) ∧
      (∀ i : I, O.normLength (T i).β ≤ c) ∧
      IsTorsionLevel T (c + 2) := by
  sorry

end Lemmas

end New.Selmer
end GRHReadable
end
