-- Prove2me | Theorems.hex_95.hex_2b.Thm_GlobalTheory_T_isFormalGroupLawHom_formalGroupLawNatMultiple
-- name    : GlobalTheory.T.isFormalGroupLawHom_formalGroupLawNatMultiple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:38:21.260797+00:00
-- url     : https://prove2.me/theorems/952b4274-57aa-502c-b47d-f1519e128ec2
-- title:
--   T: is Formal Group Law Hom formal Group Law Nat Multiple
-- statement:
--   The T construction uses the is Formal Group Law Hom formal Group Law Nat Multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormalGroupLawHomFormalGroupLawNatMultipleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormalGroupLawHomFormalGroupLawNatMultipleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_79.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormalGroupLawHomFormalGroupLawNatMultiple
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_17.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormalGroupLawHomFormalGroupLawNatMultipleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isFormalGroupLawHom_formalGroupLawNatMultiple : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), IsLaw μ → ∀ n, IsHom μ μ (nmul μ n) := by sorry
