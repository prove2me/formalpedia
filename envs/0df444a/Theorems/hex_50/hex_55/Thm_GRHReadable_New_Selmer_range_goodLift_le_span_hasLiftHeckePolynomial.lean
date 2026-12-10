-- Prove2me | Theorems.hex_50.hex_55.Thm_GRHReadable_New_Selmer_range_goodLift_le_span_hasLiftHeckePolynomial
-- name    : GRHReadable.New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:19:15.106478+00:00
-- url     : https://prove2.me/theorems/5055b242-d437-5eb7-ba78-95371025840d
-- title:
--   GRHReadable.New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.GRHReadable.New.Data.GRHReadable.New.GaloisRep.GRHReadable.New.Selmer.GRHReadable.Polynomial.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real`):
--
--   ```lean
--   theorem New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial {P : Parameters} {D : Data P}
--       (j : D.LiftIndex) (ϑ : D.Twist) :
--       (D.goodLift ϑ j).range ≤ span ℂ {y ∈ (D.goodLift ϑ j).range |
--         (∃ c : ∀ i : (D.descentPair ϑ j).ChosenIndex,
--           (ResField ((D.descentPair ϑ j).chosenPlace i))[X],
--           y ∈ (typeProjection (D.descentPair ϑ j) c).range ∧
--           IsLiftSetting (D.descentPair ϑ j) c ϑ ∧
--           (typeProjection (D.descentPair ϑ j) c).range ≤
--             ((D.descentPair ϑ j).groupAlgAction D.e₀).range) ∧
--         ∃ q : FinPlace D.E × ℕ → ℂ,
--           D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ ∧
--           (D.descentPair ϑ j).HasLiftHeckePolynomial y fun (w : FinPlace D.E) (i : ℕ) ↦
--             q (w, i)}
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace` and `GRHReadable.New.ResField` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.CMType` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Space.Form` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Parameters.instWeilDataE` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex` and `GRHReadable.New.Data.t` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair` and `GRHReadable.New.DescentPair.residueLevelChar` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.Twist`, `GRHReadable.New.Data.descentPair`, `GRHReadable.New.Data.e₀`, `GRHReadable.New.Data.goodForms`, `GRHReadable.New.Data.paramW`, `GRHReadable.New.Data.principalForms`, `GRHReadable.New.Data.signsW` and `GRHReadable.New.Data.spaceW` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.groupAlgAction` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Data.goodLift` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.DescentPair.HasLiftHeckePolynomial` (definitions bundle `GRHReadableT166` of this split); `GRHReadable.New.Selmer.IsLiftSetting` and `GRHReadable.New.Selmer.typeProjection` (definitions bundle `GRHReadableT176` of this split); `GRHReadable.New.Data.eigenPart` (definitions bundle `GRHReadableT182` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.denominatorLe_range_goodLift` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176
import Definitions.hex_a3.hex_96.Def_GRHReadableT182

section

attribute [-instance] _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real

theorem New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (ϑ : D.Twist) :
    (D.goodLift ϑ j).range ≤ span ℂ {y ∈ (D.goodLift ϑ j).range |
      (∃ c : ∀ i : (D.descentPair ϑ j).ChosenIndex,
        (ResField ((D.descentPair ϑ j).chosenPlace i))[X],
        y ∈ (typeProjection (D.descentPair ϑ j) c).range ∧
        IsLiftSetting (D.descentPair ϑ j) c ϑ ∧
        (typeProjection (D.descentPair ϑ j) c).range ≤
          ((D.descentPair ϑ j).groupAlgAction D.e₀).range) ∧
      ∃ q : FinPlace D.E × ℕ → ℂ,
        D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ ∧
        (D.descentPair ϑ j).HasLiftHeckePolynomial y fun (w : FinPlace D.E) (i : ℕ) ↦
          q (w, i)} := by
  sorry
end GRHReadable
end
