-- Prove2me | Theorems.hex_52.hex_af.Thm_GlobalTheory_QLog_LieAdd_constantCoeff_nmul
-- name    : GlobalTheory.QLog.LieAdd.constantCoeff_nmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:29:28.084792+00:00
-- url     : https://prove2.me/theorems/52af7b93-3ff0-5088-8b6a-090dcfc48252
-- title:
--   Lie Add: constant Coeff nmul
-- statement:
--   The Lie Add construction uses the constant Coeff nmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero.lean#L30-L39

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_2e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.LieAdd
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.QLog.LieAdd.constantCoeff_nmul {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (hμ : ∀ i, constantCoeff (μ i) = 0) (n : ℕ) (i : Fin d) : constantCoeff (nmul μ n i) = 0 := by sorry
