-- Prove2me | Theorems.hex_b9.hex_70.Thm_LateralTheory_EtaleTrace_Cov_kaehler_adjoin_subsingleton
-- name    : LateralTheory.EtaleTrace.Cov.kaehler_adjoin_subsingleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:30:38.777459+00:00
-- url     : https://prove2.me/theorems/b9709fda-225d-5702-9b76-3a609a672b9c
-- title:
--   Cov: kaehler adjoin subsingleton
-- statement:
--   The Cov construction uses the kaehler adjoin subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TrdegLePf.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TrdegLePf.lean#L8-L33

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_d7.hex_af.Def_Development_EtaleCohomology_EtaleTrace_TrdegLePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Cardinal IntermediateField.algebraAdjoinAdjoin
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.kaehler_adjoin_subsingleton (k K : Type) [Field k] [Field K] [Algebra k K] (s : Set K)
    (hs : Submodule.span K (KaehlerDifferential.D k K '' s) = ⊤) :
    Subsingleton Ω[K⁄(IntermediateField.adjoin k s)] := by sorry
