-- Prove2me | Theorems.hex_53.hex_8e.Thm_LateralTheory_E_LeafSecInjPf_LeafSecInj_of
-- name    : LateralTheory.E.LeafSecInjPf.LeafSecInj_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:59:36.931778+00:00
-- url     : https://prove2.me/theorems/538e3551-734c-5b14-9633-ce774481a02c
-- title:
--   Leaf Sec Inj Pf: Leaf Sec Inj of
-- statement:
--   The Leaf Sec Inj Pf construction uses the Leaf Sec Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSecInjPf.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSecInjPf.lean#L34-L37

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_ec.hex_fc.Def_Development_EtaleCohomology_EtaleSheaves_LeafSecInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSecInjPf
universe u v w

theorem LateralTheory.E.LeafSecInjPf.LeafSecInj_of : LateralTheory.E.LeafTensQIsoPf.LeafSecInj := by sorry
