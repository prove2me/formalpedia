-- Prove2me | Theorems.hex_4b.hex_9c.Thm_GRHReadable_New_Selmer_exists_mFoldTwist_selmerLengthLe_inv_ratio_le
-- name    : GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:31.595383+00:00
-- url     : https://prove2.me/theorems/4b9c0d0d-4b81-5e02-ab1b-dca40674d75e
-- title:
--   GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.GRHReadable.New.Data.GRHReadable.New.GaloisRep.GRHReadable.New.Selmer.GRHReadable.Polynomial.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real`):
--
--   ```lean
--   lemma New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le {P : Parameters} (D : Data P) {ℓ : ℕ}
--       [ThePrime ℓ] (ι : PadicIso ℓ) {A B : Type} [Finite A] [Finite B]
--       {R : A → GalRep ℓ D.E D.RowIndex} {R₁ : B → GalRep ℓ D.E Unit}
--       (hR : ∀ a : A, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R a))
--       (hR₁ : ∀ b : B, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R₁ b)) :
--       ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
--         let ϑ : D.Twist := τ.powTwist j
--         IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D) ∧
--         (∀ a : A, ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
--           HasDivisibleSelmerLengthLe ϑ.invAvatar (R a) ϑ.Q γ ζ (twistError ℓ D)) ∧
--         (∀ b : B, ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
--           HasDivisibleSelmerLengthLe ϑ.invAvatar (R₁ b) ϑ.Q γ ζ (twistError ℓ D)) ∧
--         ∀ (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
--           ‖ι.ιℓ (p.ratio ϑ s)⁻¹‖ ≤ exp (twistError ℓ D * log ℓ)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.ThePrime` and `GRHReadable.New.intQpBar` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.GalRep` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Selmer.IsAuxTwist` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex` and `GRHReadable.New.Data.TameChar` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.CriticalPair`, `GRHReadable.New.Data.LiftIndex` and `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.MFoldTwist`, `GRHReadable.New.Selmer.AbsGal`, `GRHReadable.New.Selmer.badPlaces`, `GRHReadable.New.Selmer.instCMFieldWithRoot5040E`, `GRHReadable.New.Data.CriticalPair.IsRamified` and `GRHReadable.New.Data.CriticalPair.ratio` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.MFoldTwist.powTwist` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Data.TameChar.invAvatar` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Selmer.HasDivisibleSelmerLengthLe`, `GRHReadable.New.Selmer.IsMainSummandLike` and `GRHReadable.New.Selmer.twistError` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_mFoldTwist_hasDenominatorsLe` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_8a.hex_99.Def_GRHReadableT168
import Definitions.hex_91.hex_dd.Def_GRHReadableT170
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.isStd_gridSpace_last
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

lemma New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le {P : Parameters} (D : Data P) {ℓ : ℕ}
    [ThePrime ℓ] (ι : PadicIso ℓ) {A B : Type} [Finite A] [Finite B]
    {R : A → GalRep ℓ D.E D.RowIndex} {R₁ : B → GalRep ℓ D.E Unit}
    (hR : ∀ a : A, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R a))
    (hR₁ : ∀ b : B, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R₁ b)) :
    ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
      let ϑ : D.Twist := τ.powTwist j
      IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D) ∧
      (∀ a : A, ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
        HasDivisibleSelmerLengthLe ϑ.invAvatar (R a) ϑ.Q γ ζ (twistError ℓ D)) ∧
      (∀ b : B, ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
        HasDivisibleSelmerLengthLe ϑ.invAvatar (R₁ b) ϑ.Q γ ζ (twistError ℓ D)) ∧
      ∀ (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖ι.ιℓ (p.ratio ϑ s)⁻¹‖ ≤ exp (twistError ℓ D * log ℓ) := by
  sorry
end GRHReadable
end
