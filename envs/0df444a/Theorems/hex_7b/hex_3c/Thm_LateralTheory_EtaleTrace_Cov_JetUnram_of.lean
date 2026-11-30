-- Prove2me | Theorems.hex_7b.hex_3c.Thm_LateralTheory_EtaleTrace_Cov_JetUnram_of
-- name    : LateralTheory.EtaleTrace.Cov.JetUnram_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:30:35.338919+00:00
-- url     : https://prove2.me/theorems/7b3c4a43-9434-5324-a308-cae47e97f0d7
-- title:
--   Cov: Jet Unram of
-- statement:
--   The Cov construction uses the Jet Unram of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetUnramPf.lean#L6-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetUnramPf.lean#L6-L45

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_23.hex_37.Def_Development_EtaleCohomology_EtaleTrace_JetUnramPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
open KaehlerDifferential

theorem LateralTheory.EtaleTrace.Cov.JetUnram_of : JetUnram := by sorry
