-- Prove2me | Theorems.hex_ac.hex_e0.Thm_LateralTheory_E_BinPfChains_bin_of
-- name    : LateralTheory.E.BinPfChains.bin_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:01:28.318159+00:00
-- url     : https://prove2.me/theorems/ace0a11d-f9ac-5468-b4a3-f3d1486393a0
-- title:
--   Bin Pf Chains: bin of
-- statement:
--   The Bin Pf Chains construction uses the bin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BinPfChains.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BinPfChains.lean#L24-L25

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_30.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_BinPfChains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.BinPfChains
variable (R : Type) [CommRing R]

theorem LateralTheory.E.BinPfChains.bin_of (hD : LateralTheory.E.BinPf.DescEqv) : LateralTheory.E.ProdAcycPf.Bin := by sorry
