-- Prove2me | Theorems.hex_6e.hex_63.Thm_GlobalTheory_T_quadraticField_exists_sqrt_neg_discr
-- name    : GlobalTheory.T.quadraticField_exists_sqrt_neg_discr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:49:27.475513+00:00
-- url     : https://prove2.me/theorems/6e635ec7-7472-52db-a57a-97284721d972
-- title:
--   T: quadratic Field exists sqrt neg discr
-- statement:
--   The T construction uses the quadratic Field exists sqrt neg discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFieldExistsSqrtNegDiscrStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFieldExistsSqrtNegDiscrStatement.lean#L10-L11

import Mathlib
import Definitions.hex_dd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFieldExistsSqrtNegDiscr
import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFieldExistsSqrtNegDiscrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quadraticField_exists_sqrt_neg_discr : ∀ (K : Type) [Field K] [NumberField K] (d : ℕ) (h2 : Module.finrank ℚ K = 2) (hd : discr K = -(d : ℤ)), ∃ δ : K, δ ^ 2 = -(d : K) := by sorry
