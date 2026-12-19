-- Prove2me | Theorems.hex_58.hex_57.Thm_DecompCommonAgency_corollary_5
-- name    : DecompCommonAgency.corollary_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:28.289889+00:00
-- url     : https://prove2.me/theorems/5857c274-9c9a-58d2-8c0f-cfaa0c6ad3ae
-- title:
--   Corollary 5 -- a non-degenerate upgrade menu
-- statement:
--   Under the strengthened first condition and ex-ante comparison replacing partition symmetry, there is an induced singleton-versus-upgrade profile whose second menu has at least two contracts.
--   Differences from the source:
--   - encoding: ex-ante virtual-surplus expectations are informal -> their integrability is explicit; reason: prevents Lean's non-integrable integral from becoming zero.
-- source:
--   arXiv:2604.23971v1, Corollary 5, p. 23 (PDF 25)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem corollary_5 {r : ℕ} (B : BundlingModel r) (b0 b0' : Bundle r)
    (hincreasing : ∀ q : Bundle r × Bundle r,
      StrictMonoOn (B.gross q) (Icc B.lower B.upper))
    (hproper : bundleComplement b0 ⊂ b0')
    (hupper : B.gross (b0, bundleComplement b0) B.upper < B.gross (b0, b0') B.upper)
    (hfirst : ∀ b1 : Bundle r,
      MDStar B b1 ∧
      (∀ b, virtualSurplus B (b1, b) B.lower ≤
        virtualSurplus B (b1, bundleComplement b1) B.lower) ∧
      (∀ b, virtualSurplus B (b1, b) B.lower =
          virtualSurplus B (b1, bundleComplement b1) B.lower →
        b = bundleComplement b1) ∧
      (∀ b, ¬ bundleComplement b1 ⊆ b →
        B.gross (b1, b) B.upper < B.gross (b1, bundleComplement b1) B.upper))
    (hsecond : ∀ b2 : Bundle r, ∀ t ∈ Icc B.lower B.upper,
      (∀ b, B.gross (b, b2) t ≤ B.gross (bundleComplement b2, b2) t) ∧
      (∀ b, virtualSurplus B (b, b2) t ≤
        virtualSurplus B (bundleComplement b2, b2) t) ∧
      StrictMonoOn (virtualSurplus B (bundleComplement b2, b2))
        (Icc B.lower B.upper))
    (hintegrable : ∀ b : Bundle r,
      Integrable (fun t => virtualSurplus B (b, bundleComplement b) t) B.prior)
    (hexante : ∀ b', b' ⊂ b0 →
      ∫ t, virtualSurplus B (b', bundleComplement b') t ∂B.prior ≤
        ∫ t, virtualSurplus B (b0, bundleComplement b0) t ∂B.prior) :
    ∃ p : ℝ, ∃ M : Finset (Contract r),
      IsBundlingP2IInduced B {(b0, p)} M ∧ 2 ≤ M.card := by sorry

end DecompCommonAgency
