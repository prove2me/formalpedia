-- Prove2me | Theorems.hex_7b.hex_8c.Thm_GlobalTheory_T_centraliser_compactPart_le_integral_almostAll
-- name    : GlobalTheory.T.centraliser_compactPart_le_integral_almostAll
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:09:28.035054+00:00
-- url     : https://prove2.me/theorems/7b8c1431-74de-5641-ba1e-dc042035a137
-- title:
--   T: centraliser compact Part le integral almost All
-- statement:
--   The T construction uses the centraliser compact Part le integral almost All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserCompactPartLeIntegralAlmostAllStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserCompactPartLeIntegralAlmostAllStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserCompactPartLeIntegralAlmostAll
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserCompactPartLeIntegralAlmostAllStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.centraliser_compactPart_le_integral_almostAll : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, ∀ γ : UE E n, γ.1.val.charpoly.Separable → ∀ᶠ w in cofinite, cptPart (twCent (MonoidHom.id (UL n w)) (locPt w γ)) ≤ KL n w := by sorry
