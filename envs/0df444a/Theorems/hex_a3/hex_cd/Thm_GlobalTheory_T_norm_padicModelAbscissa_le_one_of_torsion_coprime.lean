-- Prove2me | Theorems.hex_a3.hex_cd.Thm_GlobalTheory_T_norm_padicModelAbscissa_le_one_of_torsion_coprime
-- name    : GlobalTheory.T.norm_padicModelAbscissa_le_one_of_torsion_coprime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:45:33.401229+00:00
-- url     : https://prove2.me/theorems/a3cd4644-a5f1-547f-9b81-34295cffe81c
-- title:
--   T: norm padic Model Abscissa le one of torsion coprime
-- statement:
--   The T construction uses the norm padic Model Abscissa le one of torsion coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormPadicModelAbscissaLeOneOfTorsionCoprimeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormPadicModelAbscissaLeOneOfTorsionCoprimeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_b3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPadicModelAbscissaLeOneOfTorsionCoprime
import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_8c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPadicModelAbscissaLeOneOfTorsionCoprimeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_padicModelAbscissa_le_one_of_torsion_coprime : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p), GL3Theta.At D cc δ g → ∀ (N : ℕ) (v : ℂ), 0 < N → Nat.Coprime N p → (N : ℂ) * v ∈ g.abelian₂ → v ∉ g.abelian₂ → ‖GlobalTheory.EvenTheta.xAt g v‖ ≤ 1 := by sorry
