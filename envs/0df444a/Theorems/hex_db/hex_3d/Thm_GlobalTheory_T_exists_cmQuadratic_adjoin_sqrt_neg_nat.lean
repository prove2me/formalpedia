-- Prove2me | Theorems.hex_db.hex_3d.Thm_GlobalTheory_T_exists_cmQuadratic_adjoin_sqrt_neg_nat
-- name    : GlobalTheory.T.exists_cmQuadratic_adjoin_sqrt_neg_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:15:34.332624+00:00
-- url     : https://prove2.me/theorems/db3d8b2c-ed41-5285-baa1-27ead7d64d19
-- title:
--   T: exists cm Quadratic adjoin sqrt neg nat
-- statement:
--   The T construction uses the exists cm Quadratic adjoin sqrt neg nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCmQuadraticAdjoinSqrtNegNatStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCmQuadraticAdjoinSqrtNegNatStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCmQuadraticAdjoinSqrtNegNat
import Mathlib
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraMapMemMaximalRealSubfieldIff
import Definitions.hex_74.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSqrtTotallyNegative
import Definitions.hex_74.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCmQuadraticAdjoinSqrtNegNatStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_cmQuadratic_adjoin_sqrt_neg_nat : ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (p : ℕ), 0 < p → ∀ δ : Ω, δ ^ 2 = -(p : Ω) → δ ∉ Set.range (algebraMap E Ω) → ∃ Q : GlobalTheory.RealGal.QCM E Ω, Q.K = IntermediateField.adjoin E {δ} := by sorry
