-- Prove2me | Theorems.hex_a6.hex_36.Thm_GRHReadable_New_Selmer_hasTriangleCost_of_isCharacterCocycle
-- name    : GRHReadable.New.Selmer.hasTriangleCost_of_isCharacterCocycle
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:09:02.425824+00:00
-- url     : https://prove2.me/theorems/a636cee8-5282-5cfc-9c6d-5097a9753dfb
-- title:
--   GRHReadable.New.Selmer.hasTriangleCost_of_isCharacterCocycle: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.CoeffRing.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing`, `open _root_.IsDiscreteValuationRing (addVal)`, `open scoped _root_.Classical in`):
--
--   ```lean
--   lemma hasTriangleCost_of_isCharacterCocycle [Fintype Y] [Fintype K] [LinearOrder K]
--       {ty : K →o {e : Fin t // 0 < e.val}} {g₀ : AbsGal D} {sep c : ℕ}
--       (h_tri : IsPrimeTriangle ν w τ φ g₀ t ty sep c) {u : Y → AbsGal D →* Matrix n n O}
--       (hu_cont : ∀ x : Y, Continuous (u x)) {W : Type} {q : W → FinPlace D.E} {δ : W → AbsGal D}
--       (hq : IsTameGeneratorFamily 0 q δ 1) {Q : Finset (FinPlace D.E)}
--       (hq_cover : placesAboveM D ∪ .conjClosure Q ⊆ placesDividing D.E ℓ ∪ (Set.range q).conjClosure)
--       (hu_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
--         (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
--       (e : Fin t) {γ : AbsGal D} (hγ : γ ∈ inertiaAbove (placesDividing D.E ℓ)ᶜ)
--       {s : Finset (AbsGal D)} (hs : IsDetectedBy
--         (selmerModule (tateTwist ℓ D.E O e) (placesDividing D.E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O))) s)
--       {Z : Submodule O (AbsGal D → Unit → QuotSpan (ℓ ^ ν : ↑O))}
--       (hZ : ∀ z ∈ Z, IsCharacterCocycle u (cyclotomicInv ℓ D.E O ^ e.val) (withConjInv δ) γ g₀ z) :
--       HasTriangleCost Z τ (fun j : K ↦ (conjGal (τ j))⁻¹) φ (fun j : K ↦ (conjGal (φ j))⁻¹)
--         {j : K | (ty j).val = e} (ℓ ^ sep)
--         (crystallineColength (tateTwist ℓ D.E O e) u ν + length O (shaOdd ℓ D.E O e ν)) ∧
--       IsDetectedBy Z (s ∪ image (withConjInv τ) univ)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.Set.conjClosure` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.QuotSpan` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.inertiaAbove` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.CoeffRing` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.placesDividing` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.conjGal` (definitions bundle `GRHReadableT061` of this split); `GRHReadable.New.Selmer.cyclotomicInv` (definitions bundle `GRHReadableT079` of this split); `GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.selmerModule`, `GRHReadable.New.Selmer.shaOdd` and `GRHReadable.New.Selmer.tateTwist` (definitions bundle `GRHReadableT095` of this split); `GRHReadable.New.Selmer.IsTameGeneratorFamily` and `GRHReadable.New.Selmer.withConjInv` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Selmer.IsPrimeTriangle` (definitions bundle `GRHReadableT125` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.E` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Selmer.AbsGal`, `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` and `GRHReadable.New.Selmer.placesAboveM` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Selmer.HasTriangleCost`, `GRHReadable.New.Selmer.IsCharacterCocycle`, `GRHReadable.New.Selmer.IsDetectedBy` and `GRHReadable.New.Selmer.crystallineColength` (definitions bundle `GRHReadableT167` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_isCommonRibetElement_ellVal_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158
import Definitions.hex_df.hex_80.Def_GRHReadableT167

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Selmer

section RibetElement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing

open _root_.IsDiscreteValuationRing (addVal)

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D} {O : CoeffRing ℓ}

open scoped _root_.Classical in
lemma hasTriangleCost_of_isCharacterCocycle [Fintype Y] [Fintype K] [LinearOrder K]
    {ty : K →o {e : Fin t // 0 < e.val}} {g₀ : AbsGal D} {sep c : ℕ}
    (h_tri : IsPrimeTriangle ν w τ φ g₀ t ty sep c) {u : Y → AbsGal D →* Matrix n n O}
    (hu_cont : ∀ x : Y, Continuous (u x)) {W : Type} {q : W → FinPlace D.E} {δ : W → AbsGal D}
    (hq : IsTameGeneratorFamily 0 q δ 1) {Q : Finset (FinPlace D.E)}
    (hq_cover : placesAboveM D ∪ .conjClosure Q ⊆ placesDividing D.E ℓ ∪ (Set.range q).conjClosure)
    (hu_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
    (e : Fin t) {γ : AbsGal D} (hγ : γ ∈ inertiaAbove (placesDividing D.E ℓ)ᶜ)
    {s : Finset (AbsGal D)} (hs : IsDetectedBy
      (selmerModule (tateTwist ℓ D.E O e) (placesDividing D.E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O))) s)
    {Z : Submodule O (AbsGal D → Unit → QuotSpan (ℓ ^ ν : ↑O))}
    (hZ : ∀ z ∈ Z, IsCharacterCocycle u (cyclotomicInv ℓ D.E O ^ e.val) (withConjInv δ) γ g₀ z) :
    HasTriangleCost Z τ (fun j : K ↦ (conjGal (τ j))⁻¹) φ (fun j : K ↦ (conjGal (φ j))⁻¹)
      {j : K | (ty j).val = e} (ℓ ^ sep)
      (crystallineColength (tateTwist ℓ D.E O e) u ν + length O (shaOdd ℓ D.E O e ν)) ∧
    IsDetectedBy Z (s ∪ image (withConjInv τ) univ) := by
  sorry

end RibetElement

end New.Selmer
end GRHReadable
end
