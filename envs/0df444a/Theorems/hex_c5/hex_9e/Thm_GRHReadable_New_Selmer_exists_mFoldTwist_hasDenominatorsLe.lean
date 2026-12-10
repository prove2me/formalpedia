-- Prove2me | Theorems.hex_c5.hex_9e.Thm_GRHReadable_New_Selmer_exists_mFoldTwist_hasDenominatorsLe
-- name    : GRHReadable.New.Selmer.exists_mFoldTwist_hasDenominatorsLe
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:15:59.807654+00:00
-- url     : https://prove2.me/theorems/c59e05b1-6e27-5ec6-9031-416717abc8e9
-- title:
--   GRHReadable.New.Selmer.exists_mFoldTwist_hasDenominatorsLe: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.GRHReadable.New.Data.GRHReadable.New.GaloisRep.GRHReadable.New.Selmer.GRHReadable.Polynomial.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real`):
--
--   ```lean
--   lemma New.Selmer.exists_mFoldTwist_hasDenominatorsLe {P : Parameters} (D : Data P) {ℓ : ℕ}
--       [ThePrime ℓ] (ι : PadicIso ℓ) :
--       ∃ τ : D.MFoldTwist, ℓ.Coprime τ.normQ ∧
--         (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
--           ‖ι.ιℓ (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (twistError ℓ D * log ℓ)) ∧
--         ∀ j : D.LiftIndex, D.HasDenominatorsLe ι.ιℓ (τ.powTwist j) j (clearingBound D ℓ * log ℓ +
--           padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.StdClasses` (definitions bundle `GRHReadableT108` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.E` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.CriticalPair`, `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.chosenLevel`, `GRHReadable.New.Data.TameChar.normQ` and `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.MFoldTwist`, `GRHReadable.New.Data.CriticalPair.IsRamified` and `GRHReadable.New.Data.CriticalPair.ratio` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.HasDenominatorsLe` and `GRHReadable.New.Data.MFoldTwist.powTwist` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Selmer.twistError` (definitions bundle `GRHReadableT176` of this split); `GRHReadable.New.Selmer.clearingBound` (definitions bundle `GRHReadableT185` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.exists_isRegularFamily` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_8a.hex_99.Def_GRHReadableT168
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185

section

attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps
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

lemma New.Selmer.exists_mFoldTwist_hasDenominatorsLe {P : Parameters} (D : Data P) {ℓ : ℕ}
    [ThePrime ℓ] (ι : PadicIso ℓ) :
    ∃ τ : D.MFoldTwist, ℓ.Coprime τ.normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖ι.ιℓ (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (twistError ℓ D * log ℓ)) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe ι.ιℓ (τ.powTwist j) j (clearingBound D ℓ * log ℓ +
        padicValNat ℓ (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log ℓ) := by
  sorry
end GRHReadable
end
