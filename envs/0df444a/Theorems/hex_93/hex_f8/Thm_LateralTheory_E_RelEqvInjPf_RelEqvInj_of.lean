-- Prove2me | Theorems.hex_93.hex_f8.Thm_LateralTheory_E_RelEqvInjPf_RelEqvInj_of
-- name    : LateralTheory.E.RelEqvInjPf.RelEqvInj_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T16:36:02.262675+00:00
-- url     : https://prove2.me/theorems/93f872e3-4aff-5d4c-a339-d851b6bc600a
-- title:
--   Rel Eqv Inj Pf: Rel Eqv Inj of
-- statement:
--   The Rel Eqv Inj Pf construction uses the Rel Eqv Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelEqvInjPf.lean#L141-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelEqvInjPf.lean#L141-L145

import Definitions.hex_68.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_RelDescPf
import Definitions.hex_bf.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_RelEqvInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.RelEqvInjPf
set_option linter.unusedSectionVars false
variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

theorem LateralTheory.E.RelEqvInjPf.RelEqvInj_of : LateralTheory.E.RelDescPf.RelEqvInj := by sorry
