-- Prove2me | Theorems.hex_53.hex_b1.Thm_GlobalTheory_UnitOrbCount_ell_mul
-- name    : GlobalTheory.UnitOrbCount.ell_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:21:32.061471+00:00
-- url     : https://prove2.me/theorems/53b14987-94e5-53af-a0bd-9bea791ab075
-- title:
--   Unit Orb Count: ell mul
-- statement:
--   The Unit Orb Count construction uses the ell mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KapOrbUnitEqOne.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KapOrbUnitEqOne.lean#L55-L65

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralUnitIndicatorEventuallyOneClassStatement
import Definitions.hex_35.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyExistsIntegralCharpolySplitPlaceStatement
import Definitions.hex_1c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralElementCharPolyNonsplitStatement
import Definitions.hex_b5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSameSeparableCharpolySplitPlaceStatement
import Definitions.hex_6f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyUnitaryConjOfSameEllipticCharpolyInertStatement
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapOrbUnitEqOne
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
open GlobalTheory GlobalTheory.UnitOrbCount
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.UnitOrbCount.ell_mul {n : ℕ} (p₁ p₂ : E[X]) (h1 : p₁ ∈ Ell E p₁.natDegree) (h2 : p₂ ∈ Ell E p₂.natDegree)
    (hc : IsCoprime p₁ p₂) (hn : p₁.natDegree + p₂.natDegree = n) : p₁ * p₂ ∈ Ell E n := by sorry
