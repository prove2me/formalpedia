-- Prove2me | Theorems.hex_ab.hex_fc.Thm_GlobalTheory_HeckeVal_finite_order
-- name    : GlobalTheory.HeckeVal.finite_order
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:57:48.997912+00:00
-- url     : https://prove2.me/theorems/abfc7f29-4dd1-5e83-80db-e73c1c4efd24
-- title:
--   Hecke Val: finite order
-- statement:
--   The Hecke Val construction uses the finite order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryHeckeCharacterValues.lean#L221-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryHeckeCharacterValues.lean#L221-L228

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
variable (D : D7)
variable {D} {N : ℕ} (χ : HeckeU D N)

theorem GlobalTheory.HeckeVal.finite_order (u : (AE D)ˣ) (hu : IntU D u) : ∃ m : ℕ, 0 < m ∧ χ.f u ^ m = 1 := by sorry
