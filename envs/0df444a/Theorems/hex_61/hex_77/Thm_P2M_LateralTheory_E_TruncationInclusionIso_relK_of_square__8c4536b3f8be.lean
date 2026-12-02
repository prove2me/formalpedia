-- Prove2me | Theorems.hex_61.hex_77.Thm_P2M_LateralTheory_E_TruncationInclusionIso_relK_of_square__8c4536b3f8be
-- name    : P2M_LateralTheory_E_TruncationInclusionIso_relK_of_square__8c4536b3f8be
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:07.898183+00:00
-- url     : https://prove2.me/theorems/61773b08-5d19-55d9-9206-2dfea23b87ef
-- title:
--   P2 M Lateral Theory E Truncation Inclusion Iso rel K of square  8c4536b3f8be: P2 M Lateral Theory E Truncation Inclusion Iso rel K of square  8c4536b3f8be
-- statement:
--   The P2 M Lateral Theory E Truncation Inclusion Iso rel K of square  8c4536b3f8be construction uses the P2 M Lateral Theory E Truncation Inclusion Iso rel K of square  8c4536b3f8be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L98-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L98-L113

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf LateralTheory.E.TruncPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncationInclusionIso
variable (R : Type) [CommRing R] (F : Shv R)

theorem P2M_LateralTheory_E_TruncationInclusionIso_relK_of_square__8c4536b3f8be {K L K' L' : Cx R} (f : K ⟶ L) (f' : K' ⟶ L') (g : K' ⟶ K) (h : L' ⟶ L)
    (w : f' ≫ h = g ≫ f) (n : ℤ)
    (hg : ∀ m : ℤ, m ≤ n → Function.Bijective (HK.pull R g F m))
    (hh : ∀ m : ℤ, m ≤ n → Function.Bijective (HK.pull R h F m))
    (hf' : RelK R F n f') : RelK R F n f := by sorry

alias «LateralTheory».«E».«TruncationInclusionIso».«relK_of_square'» := P2M_LateralTheory_E_TruncationInclusionIso_relK_of_square__8c4536b3f8be
