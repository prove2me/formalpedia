-- Prove2me | Theorems.hex_93.hex_ad.Thm_LateralTheory_E_LeafShMapZeroPf_zero_of
-- name    : LateralTheory.E.LeafShMapZeroPf.zero_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:51:34.519341+00:00
-- url     : https://prove2.me/theorems/93adce9b-cbdf-56bc-b45c-aebb0d0a4fd3
-- title:
--   Leaf Sh Map Zero Pf: zero of
-- statement:
--   The Leaf Sh Map Zero Pf construction uses the zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZeroSheafMaps.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZeroSheafMaps.lean#L30-L40

import Definitions.hex_6b.hex_42.Def_Development_EtaleCohomology_EtaleSheaves_LeafDegCut
import Definitions.hex_67.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafShMapZeroPf
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut

theorem LateralTheory.E.LeafShMapZeroPf.zero_of (hA : EtaleLift') (hB : LeafGen) (B : Scheme.{0}) (q : ℕ) (K K' : DerivedCategory (SShv B q))
    (f : K ⟶ K')
    (h : ∀ (U : B.Etale) (x : (OU B q).obj U ⟶ K), Cov U (fun U' a => (OU B q).map a ≫ x ≫ f = 0)) :
    (DerivedCategory.homologyFunctor (SShv B q) 0).map f = 0 := by sorry
