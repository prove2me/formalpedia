-- Prove2me | Theorems.hex_b9.hex_aa.Thm_LateralTheory_EtaleFoundations_AcycPf_alt_const
-- name    : LateralTheory.EtaleFoundations.AcycPf.alt_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:12.518331+00:00
-- url     : https://prove2.me/theorems/b9aad256-5a7d-59cd-9f23-84039ccde99f
-- title:
--   Acyc Pf: alt const
-- statement:
--   The Acyc Pf construction uses the alt const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L104-L108

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf

theorem LateralTheory.EtaleFoundations.AcycPf.alt_const {N : ℕ} (p : ℕ) (Y : Pr N →₀ ℤ) :
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (if p = 0 then Y else 0) = 0 := by sorry
