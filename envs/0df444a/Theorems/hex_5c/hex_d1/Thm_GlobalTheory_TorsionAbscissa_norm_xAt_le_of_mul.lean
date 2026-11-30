-- Prove2me | Theorems.hex_5c.hex_d1.Thm_GlobalTheory_TorsionAbscissa_norm_xAt_le_of_mul
-- name    : GlobalTheory.TorsionAbscissa.norm_xAt_le_of_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:06:53.227329+00:00
-- url     : https://prove2.me/theorems/5cd1ed4b-baf0-5e74-90b7-fd5e5ba966b0
-- title:
--   Torsion Abscissa: norm x At le of mul
-- statement:
--   The Torsion Abscissa construction uses the norm x At le of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormPadicModelAbscissaLeOneOfTorsionCoprime.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormPadicModelAbscissaLeOneOfTorsionCoprime.lean#L11-L13

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
import Definitions.hex_b3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPadicModelAbscissaLeOneOfTorsionCoprime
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
open GlobalTheory GlobalTheory.TorsionAbscissa

theorem GlobalTheory.TorsionAbscissa.norm_xAt_le_of_mul : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p), GL3Theta.At D cc δ g → ∀ (N : ℕ) (v : ℂ), 0 < N → Nat.Coprime N p → (N : ℂ) * v ∈ g.abelian₂ → v ∉ g.abelian₂ → ‖GlobalTheory.EvenTheta.xAt g v‖ ≤ 1 := by sorry
