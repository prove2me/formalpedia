-- Prove2me | Theorems.hex_b6.hex_21.Thm_LateralTheory_E_PtsPf_surj_phiA
-- name    : LateralTheory.E.PtsPf.surj_phiA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:28.547474+00:00
-- url     : https://prove2.me/theorems/b6212208-5922-5035-98c5-76bb75d36e21
-- title:
--   Pts Pf: surj phi A
-- statement:
--   The Pts Pf construction uses the surj phi A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdACFField.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdACFField.lean#L47-L58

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

theorem LateralTheory.E.PtsPf.surj_phiA (R : CommRingCat.{0}) : Surjective (Spec.map (CommRingCat.ofHom (phiA R))) := by sorry
