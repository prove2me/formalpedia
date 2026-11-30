-- Prove2me | Theorems.hex_4c.hex_ae.Thm_LateralTheory_E_LeafSHSysPf_SHofCof
-- name    : LateralTheory.E.LeafSHSysPf.SHofCof
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:02.979269+00:00
-- url     : https://prove2.me/theorems/4caedd6f-74eb-5392-a041-25c193a9b1c7
-- title:
--   Leaf SHSys Pf: SHof Cof
-- statement:
--   The Leaf SHSys Pf construction uses the SHof Cof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L123-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L123-L165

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
open Polynomial IsLocalRing

theorem LateralTheory.E.LeafSHSysPf.SHofCof : LeafSHofCof := by sorry
