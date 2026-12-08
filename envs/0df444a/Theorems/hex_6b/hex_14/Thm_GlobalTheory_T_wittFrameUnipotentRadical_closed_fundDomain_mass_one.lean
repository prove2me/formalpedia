-- Prove2me | Theorems.hex_6b.hex_14.Thm_GlobalTheory_T_wittFrameUnipotentRadical_closed_fundDomain_mass_one
-- name    : GlobalTheory.T.wittFrameUnipotentRadical_closed_fundDomain_mass_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:14:49.973223+00:00
-- url     : https://prove2.me/theorems/6b14e2a2-302b-5487-bca6-aaafdb528f3f
-- title:
--   T: witt Frame Unipotent Radical closed fund Domain mass one
-- statement:
--   The T construction uses the witt Frame Unipotent Radical closed fund Domain mass one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameUnipotentRadicalClosedFundDomainMassOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameUnipotentRadicalClosedFundDomainMassOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameUnipotentRadicalClosedFundDomainMassOne
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_b6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameUnipotentRadicalClosedFundDomainMassOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wittFrameUnipotentRadical_closed_fundDomain_mass_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → IsClosed (unipRad σ J X : Set (GAd σ J)) ∧ ∃ (ν : Measure (unipRad σ J X)) (DN : Set (unipRad σ J X)), ν.IsHaarMeasure ∧ IsFundamentalDomain ((ratPts σ J).subgroupOf (unipRad σ J X)) DN ν ∧ ν DN = 1 := by sorry
