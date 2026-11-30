-- Prove2me | Theorems.hex_60.hex_ac.Thm_LateralTheory_E_PtsPf_Pts_of
-- name    : LateralTheory.E.PtsPf.Pts_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:30.266151+00:00
-- url     : https://prove2.me/theorems/60acda2c-18e4-5b03-b1c1-a63819202e87
-- title:
--   Pts Pf: Pts of
-- statement:
--   The Pts Pf construction uses the Pts of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdACFField.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdACFField.lean#L60-L80

import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
import Definitions.hex_38.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProdACFField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut
open LateralTheory LateralTheory.E LateralTheory.E.PtsPf
attribute [local instance] PrimeSpectrum.isPrime

theorem LateralTheory.E.PtsPf.Pts_of : Pts := by sorry
