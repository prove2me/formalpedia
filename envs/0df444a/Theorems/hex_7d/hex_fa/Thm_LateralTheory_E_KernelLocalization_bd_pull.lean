-- Prove2me | Theorems.hex_7d.hex_fa.Thm_LateralTheory_E_KernelLocalization_bd_pull
-- name    : LateralTheory.E.KernelLocalization.bd_pull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:26.581246+00:00
-- url     : https://prove2.me/theorems/7dfabe70-830a-5585-a707-9e45cce06108
-- title:
--   Kernel Localization: bd pull
-- statement:
--   The Kernel Localization construction uses the bd pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KernelLocalization/RangeOfBd.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KernelLocalization/RangeOfBd.lean#L13-L22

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

theorem LateralTheory.E.KernelLocalization.bd_pull {U E : Spc} (f : U ⟶ E) (m n : ℤ) (h : 1 + m = n) (w : H R E F m) :
    bd R F f m n h (pull R f F m w) = 0 := by sorry
