-- Prove2me | Theorems.hex_94.hex_bc.Thm_LateralTheory_EtaleFoundations_cupflip_ev_ext_pf
-- name    : LateralTheory.EtaleFoundations.cupflip_ev_ext_pf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:55.942936+00:00
-- url     : https://prove2.me/theorems/94bcb87c-e969-5a6e-8cd4-de0ccdeb7e25
-- title:
--   Etale Foundations: cupflip ev ext pf
-- statement:
--   The Etale Foundations construction uses the cupflip ev ext pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CcAwFlipPf.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CcAwFlipPf.lean#L9-L20

import Definitions.hex_24.hex_b4.Def_Development_EtaleCohomology_TateTwists_CcCupFlipPf
import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_73.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleFreeModuleCohomologyHomOfComponents
import Definitions.hex_11.hex_cb.Def_Development_EtaleCohomology_TateTwists_EtaleCochainComplexBasicPropertiesOfComponents
import Definitions.hex_99.hex_eb.Def_Development_EtaleCohomology_TateTwists_EtaleEvaluationMapConstructionOfComponents
import Definitions.hex_0c.hex_3b.Def_Development_EtaleCohomology_TateTwists_CcAwFlipPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem LateralTheory.EtaleFoundations.cupflip_ev_ext_pf : LateralTheory.EtaleFoundations.cupflip_ev_ext := by sorry
