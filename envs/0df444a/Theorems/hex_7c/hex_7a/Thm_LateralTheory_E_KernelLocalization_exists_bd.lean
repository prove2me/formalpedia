-- Prove2me | Theorems.hex_7c.hex_7a.Thm_LateralTheory_E_KernelLocalization_exists_bd
-- name    : LateralTheory.E.KernelLocalization.exists_bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:26.036141+00:00
-- url     : https://prove2.me/theorems/7c7ac250-715b-50b0-9bbd-86c5548dc298
-- title:
--   Kernel Localization: exists bd
-- statement:
--   The Kernel Localization construction uses the exists bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KernelLocalization/RangeOfBd.lean#L24-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KernelLocalization/RangeOfBd.lean#L24-L52

import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex CochainComplex.HomComplex LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization
variable (R : Type) [CommRing R] (F : Shv R)

theorem LateralTheory.E.KernelLocalization.exists_bd {U E : Spc} (f : U ⟶ E) (m n : ℤ) (h : 1 + m = n) (z : Hrel R f F n) (hz : fgt R f F n z = 0) :
    ∃ y, bd R F f m n h y = z := by sorry
