-- Prove2me | Theorems.hex_c7.hex_0b.Thm_GlobalTheory_LatticeAreaBound_discr_eq
-- name    : GlobalTheory.LatticeAreaBound.discr_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:50:29.652561+00:00
-- url     : https://prove2.me/theorems/c70bad6c-5153-53a9-97d5-44dcdd44e97a
-- title:
--   Lattice Area Bound: discr eq
-- statement:
--   The Lattice Area Bound construction uses the discr eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AreaBoundedOfDiscrEqOne.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AreaBoundedOfDiscrEqOne.lean#L21-L24

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators UpperHalfPlane Real
open GlobalTheory GlobalTheory.LatticeAreaBound

theorem GlobalTheory.LatticeAreaBound.discr_eq (L : PeriodPair) (Λ : AddSubgroup ℂ) (h : ∀ z, z ∈ Λ ↔ z ∈ L.lattice) :
    TaylorLogMetric.discr Λ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by sorry
