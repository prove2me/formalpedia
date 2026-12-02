-- Prove2me | Theorems.hex_da.hex_e2.Thm_LateralTheory_E_ZariskiLocalCech_ZarLocal_of
-- name    : LateralTheory.E.ZariskiLocalCech.ZarLocal_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:41:14.987952+00:00
-- url     : https://prove2.me/theorems/dae233e5-9ac1-5861-b582-59e966405f49
-- title:
--   Zariski Local Cech: Zar Local of
-- statement:
--   The Zariski Local Cech construction uses the Zar Local of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZariskiLocalCech.lean#L63-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZariskiLocalCech.lean#L63-L86

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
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
open LateralTheory LateralTheory.E LateralTheory.E.ZariskiLocalCech

theorem LateralTheory.E.ZariskiLocalCech.ZarLocal_of (hCop : t_E3Cut.Coprod) (hCS : CechSigma) : t_E3Cut.ZarLocal := by sorry
