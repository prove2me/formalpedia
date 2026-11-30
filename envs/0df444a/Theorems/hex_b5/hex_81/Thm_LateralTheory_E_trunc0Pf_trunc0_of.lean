-- Prove2me | Theorems.hex_b5.hex_81.Thm_LateralTheory_E_trunc0Pf_trunc0_of
-- name    : LateralTheory.E.trunc0Pf.trunc0_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:56.291319+00:00
-- url     : https://prove2.me/theorems/b58101e2-69ba-535d-84af-e03dbb1fd361
-- title:
--   trunc0 Pf: trunc0 of
-- statement:
--   The trunc0 Pf construction uses the trunc0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CochainComplexSingleFunctorZeroMapFZero.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CochainComplexSingleFunctorZeroMapFZero.lean#L57-L59

import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_ce.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_CochainComplexSingleFunctorZeroMapFZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits ZeroObject
open LateralTheory LateralTheory.E LateralTheory.E.trunc0Pf
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]

theorem LateralTheory.E.trunc0Pf.trunc0_of : LateralTheory.E.stupidPf.trunc0 := by sorry
