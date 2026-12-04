-- Prove2me | Theorems.hex_b5.hex_6c.Thm_GlobalTheory_NMulHom_isHom_nmul
-- name    : GlobalTheory.NMulHom.isHom_nmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:57:34.211087+00:00
-- url     : https://prove2.me/theorems/b56c4422-28ff-5a87-a45b-3fe74d758a5f
-- title:
--   NMul Hom: is Hom nmul
-- statement:
--   The NMul Hom construction uses the is Hom nmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormalGroupLawHomFormalGroupLawNatMultiple.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormalGroupLawHomFormalGroupLawNatMultiple.lean#L11-L13

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_5d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomNmulOfIsLaw
import Definitions.hex_79.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormalGroupLawHomFormalGroupLawNatMultiple
import Theorems.hex_ca.hex_59.Thm_GlobalTheory_NMulEndo_isHom_nmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
open GlobalTheory GlobalTheory.NMulHom

theorem GlobalTheory.NMulHom.isHom_nmul : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R),
    IsLaw μ → ∀ n, IsHom μ μ (nmul μ n) := by sorry
