-- Prove2me | Theorems.hex_d9.hex_47.Thm_GlobalTheory_ArchFree_coord_coord_conj_le
-- name    : GlobalTheory.ArchFree.coord.coord_conj_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:55:25.571366+00:00
-- url     : https://prove2.me/theorems/d9472c81-58fa-5c1a-8406-1f3b6e4495c7
-- title:
--   coord: coord conj le
-- statement:
--   The coord construction uses the coord conj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairCoordinateConjugatesBounded.lean#L16-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairCoordinateConjugatesBounded.lean#L16-L69

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_c4.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPairCoordinatesConjugateBound
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLeStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_00.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateJetBoundVacuumTorsionTranslateStatement
import Definitions.hex_39.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TestVectorAdelicPairTranslatesMovedLatticeVacuumStatement
import Definitions.hex_ee.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumImageIntertwinerSelfDualPairStatement
import Definitions.hex_53.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairCoordinateConjugatesBounded
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_2b.hex_a9.Thm_GlobalTheory_NormSum_CoordConj_coord_conj_le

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
open GlobalTheory GlobalTheory.ArchFree GlobalTheory.ArchFree.coord

theorem GlobalTheory.ArchFree.coord.coord_conj_le : ∀ (D : D7), ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (t0 : ℂ) (Q : ℕ), Crv D cc δ → GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (P : Pair D cc δ t0 Q), 0 < Q → ∀ (B : ℝ), 1 ≤ B → (∀ τ, (P.n τ : ℝ) ≤ 2 * B) → ∀ (ρ : Qbar →ₐ[ℚ] ℂ) t0', GL3Theta.IsTwoTorsionPointUnkilled D (lamConj Qbar ρ (lamOf D cc δ)) t0' → ∀ h T, P.coord h T ∈ Qbar ∧ ‖cj Qbar ρ (P.coord h T)‖ ^ 2 ≤ (Nat.card (Cls D P.a (intG D P.a)) : ℝ) ^ 2 * (Q : ℝ) ^ (P.a * P.d) * (((P.a.factorial : ℝ) ^ (∑ τ, P.n τ)) ^ 2 * (3 * (2 * ((fF D * P.a * P.d : ℕ) : ℝ) * D.host.rdE + 1) ^ (fF D * P.a * P.d) * nrm1Sq (lamConj Qbar ρ (lamOf D cc δ)) (GL3Theta.th0 (lamConj Qbar ρ (lamOf D cc δ)) t0') ^ (fF D * P.a * P.d) * (2 * Real.exp 1 * Real.pi * B / area (lamConj Qbar ρ (lamOf D cc δ))) ^ (P.a * ∑ τ, P.n τ))) := by sorry
