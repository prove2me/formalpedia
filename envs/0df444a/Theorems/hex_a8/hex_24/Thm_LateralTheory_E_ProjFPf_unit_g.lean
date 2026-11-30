-- Prove2me | Theorems.hex_a8.hex_24.Thm_LateralTheory_E_ProjFPf_unit_g
-- name    : LateralTheory.E.ProjFPf.unit_g
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:24:23.959398+00:00
-- url     : https://prove2.me/theorems/a824a884-71d6-5eb5-a390-8eb65418ccd9
-- title:
--   Proj FPf: unit g
-- statement:
--   The Proj FPf construction uses the unit g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjFPf.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjFPf.lean#L68-L70

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d4.hex_99.Def_Development_EtaleCohomology_EtaleSheaves_ProjFPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
open LateralTheory LateralTheory.E LateralTheory.E.ProjFPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] (f g : S)

theorem LateralTheory.E.ProjFPf.unit_g : IsUnit (algebraMap S (Localization.Away (f * g)) g) := by sorry
