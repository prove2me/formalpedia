-- Prove2me | Theorems.hex_7e.hex_1e.Thm_GRHReadable_New_Selmer_exists_length_le_loss_add_crystallineSelmerLength
-- name    : GRHReadable.New.Selmer.exists_length_le_loss_add_crystallineSelmerLength
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:12:13.277494+00:00
-- url     : https://prove2.me/theorems/7e1e54c0-6624-5335-8fbc-830c29022dd0
-- title:
--   GRHReadable.New.Selmer.exists_length_le_loss_add_crystallineSelmerLength: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.CoeffRing.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing`, `open _root_.IsDiscreteValuationRing (addVal)`):
--
--   ```lean
--   lemma exists_length_le_loss_add_crystallineSelmerLength {ν : ℕ} {w : K → FinPlace D.E}
--       {τ φ : K → AbsGal D} {O : CoeffRing ℓ} (hw : IsTameGeneratorFamily ν w τ φ)
--       {t : ℕ} {Q : Finset (FinPlace D.E)} {T : AbsGal D →* Matrix r r O}
--       {u : Y → AbsGal D →* Matrix n n O}
--       {F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.val))}
--       {C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.val) → O[X] → Prop}
--       {U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
--       (hu_cl : ∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
--       (hT_cl : ∀ (v : placesDividing D.E ℓ) (i : Option (Fin t)),
--         InClass (F v) (C v) (U v) (localLattice (summandRep T i) v))
--       (h_sum : ∑ i : Option (Fin t), ∑ v : placesDividing D.E ℓ, O.normLength
--         (Lift.dualDefect (InClass (F v) (C v) (U v)) (localLattice (summandRep T i) v).tateDual) ≤
--         card r * localDefectBound D ℓ)
--       (hu_cont : ∀ x : Y, Continuous (u x))
--       (hu_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
--         (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
--       (hT_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)ᶜ, T g = 1)
--       (γ : AbsGal D) {sel : ℝ≥0∞} (h_selT : O.normLength (crystallineSelmerLength T Q γ) ≤ sel)
--       (h_fin : sel ≠ ⊤) :
--       ∃ (b₀ : ℕ) (lossT : ℕ∞),
--         length O (ribetCocyclesVanishingOn u T (DivisibleQuot O) (.range (withConjInv τ)) γ) ≤ b₀ ∧
--         (b₀ : ℕ∞) = lossT + crystallineSelmerLength T Q γ ∧
--         O.normLength lossT +
--             ∑ e : Fin t, O.normLength (crystallineColength (tateTwist ℓ D.E O e) u ν) ≤
--           card r * localDefectBound D ℓ
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.decompGroup` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.Set.conjClosure` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.placeOver` and `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.inertiaAbove` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.CoeffRing` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.placesDividing` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.Selmer.DivisibleQuot` (definitions bundle `GRHReadableT059` of this split); `GRHReadable.New.instFintypeElemFinPlacePlacesDividing` (definitions bundle `GRHReadableT065` of this split); `GRHReadable.New.Lift.InClass` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.GaloisRep.PadicPlaceEmbedding` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.CoeffRing.normLength` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Lift.dualDefect` and `GRHReadable.New.Lift.GalLattice.tateDual` (definitions bundle `GRHReadableT089` of this split); `GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.Selmer.tateTwist` (definitions bundle `GRHReadableT095` of this split); `GRHReadable.New.Selmer.IsTameGeneratorFamily` and `GRHReadable.New.Selmer.withConjInv` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.E` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Selmer.AbsGal`, `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` and `GRHReadable.New.Selmer.placesAboveM` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Selmer.SummandCoordIndex`, `GRHReadable.New.Selmer.crystallineColength`, `GRHReadable.New.Selmer.instDecidableEqSummandCoordIndex`, `GRHReadable.New.Selmer.instFintypeSummandCoordIndex`, `GRHReadable.New.Selmer.localChart`, `GRHReadable.New.Selmer.ribetCocyclesVanishingOn` and `GRHReadable.New.Selmer.summandRep` (definitions bundle `GRHReadableT167` of this split); `GRHReadable.New.Selmer.crystallineSelmerLength`, `GRHReadable.New.Selmer.localDefectBound` and `GRHReadable.New.Selmer.localLattice` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_isCommonRibetElement_ellVal_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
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

section RibetColumns

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing

open _root_.IsDiscreteValuationRing (addVal)

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype Y] [Fintype r] [DecidableEq r]

lemma exists_length_le_loss_add_crystallineSelmerLength {ν : ℕ} {w : K → FinPlace D.E}
    {τ φ : K → AbsGal D} {O : CoeffRing ℓ} (hw : IsTameGeneratorFamily ν w τ φ)
    {t : ℕ} {Q : Finset (FinPlace D.E)} {T : AbsGal D →* Matrix r r O}
    {u : Y → AbsGal D →* Matrix n n O}
    {F : ∀ v : placesDividing D.E ℓ, Filter (decompGroup (AbsGal D) (placeOver v.val))}
    {C : ∀ v : placesDividing D.E ℓ, decompGroup (AbsGal D) (placeOver v.val) → O[X] → Prop}
    {U : placesDividing D.E ℓ → (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (hu_cl : ∀ (v : placesDividing D.E ℓ) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
    (hT_cl : ∀ (v : placesDividing D.E ℓ) (i : Option (Fin t)),
      InClass (F v) (C v) (U v) (localLattice (summandRep T i) v))
    (h_sum : ∑ i : Option (Fin t), ∑ v : placesDividing D.E ℓ, O.normLength
      (Lift.dualDefect (InClass (F v) (C v) (U v)) (localLattice (summandRep T i) v).tateDual) ≤
      card r * localDefectBound D ℓ)
    (hu_cont : ∀ x : Y, Continuous (u x))
    (hu_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
    (hT_unr : ∀ g ∈ inertiaAbove (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)ᶜ, T g = 1)
    (γ : AbsGal D) {sel : ℝ≥0∞} (h_selT : O.normLength (crystallineSelmerLength T Q γ) ≤ sel)
    (h_fin : sel ≠ ⊤) :
    ∃ (b₀ : ℕ) (lossT : ℕ∞),
      length O (ribetCocyclesVanishingOn u T (DivisibleQuot O) (.range (withConjInv τ)) γ) ≤ b₀ ∧
      (b₀ : ℕ∞) = lossT + crystallineSelmerLength T Q γ ∧
      O.normLength lossT +
          ∑ e : Fin t, O.normLength (crystallineColength (tateTwist ℓ D.E O e) u ν) ≤
        card r * localDefectBound D ℓ := by
  sorry

end RibetColumns

end New.Selmer
end GRHReadable
end
