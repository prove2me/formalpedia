-- Prove2me | Theorems.hex_4a.hex_c0.Thm_LateralTheory_E_LeafSHSysPf_LeafSHSys_of
-- name    : LateralTheory.E.LeafSHSysPf.LeafSHSys_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:33:05.84276+00:00
-- url     : https://prove2.me/theorems/4ac0c8e1-efeb-4a89-9237-7a8a144f5e15
-- title:
--   Leaf SHSys Pf: Leaf SHSys of
-- statement:
--   The Leaf SHSys Pf construction uses the Leaf SHSys of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L167-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L167-L184

import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSysPf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBStalkPf
attribute [instance] NSys.cat NSys.filt

theorem LateralTheory.E.LeafSHSysPf.LeafSHSys_of (hN : LeafNSys) (hA : LeafSHofCof) : LeafSHSys := by sorry
