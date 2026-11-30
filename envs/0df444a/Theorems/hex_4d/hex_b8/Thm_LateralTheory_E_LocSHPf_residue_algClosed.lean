-- Prove2me | Theorems.hex_4d.hex_b8.Thm_LateralTheory_E_LocSHPf_residue_algClosed
-- name    : LateralTheory.E.LocSHPf.residue_algClosed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:03.812617+00:00
-- url     : https://prove2.me/theorems/4db86d8f-a859-5442-ac6b-62dc85277f56
-- title:
--   Loc SHPf: residue alg Closed
-- statement:
--   The Loc SHPf construction uses the residue alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSHPf.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSHPf.lean#L69-L76

import Definitions.hex_9e.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ZarLocalPf
import Definitions.hex_5c.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LocSHPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocSHPf

theorem LateralTheory.E.LocSHPf.residue_algClosed (R : Type) [CommRing R] [IsLocalRing R] (hR : AIC R) : IsAlgClosed (ResidueField R) := by sorry
