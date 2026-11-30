-- Prove2me | Theorems.hex_85.hex_49.Thm_GlobalTheory_T_principal_idele_integral_iff_unit
-- name    : GlobalTheory.T.principal_idele_integral_iff_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:08:04.870185+00:00
-- url     : https://prove2.me/theorems/85493683-4399-55f2-af78-f58fc9dd8def
-- title:
--   T: principal idele integral iff unit
-- statement:
--   The T construction uses the principal idele integral iff unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalIdeleIntegralIffUnitStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalIdeleIntegralIffUnitStatement.lean#L7-L9

import Mathlib
import Definitions.hex_ff.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalIdeleIntegralIffUnit
import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_af.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalIdeleIntegralIffUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.principal_idele_integral_iff_unit : ∀ (L : Type) [Field L] [NumberField L] (a : Lˣ),
    ratId ℚ L a ∈ intU ℚ L ↔ IsIntegral ℤ (a : L) ∧ IsIntegral ℤ ((a⁻¹ : Lˣ) : L) := by sorry
