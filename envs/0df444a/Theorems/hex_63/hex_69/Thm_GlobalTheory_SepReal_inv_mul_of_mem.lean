-- Prove2me | Theorems.hex_63.hex_69.Thm_GlobalTheory_SepReal_inv_mul_of_mem
-- name    : GlobalTheory.SepReal.inv_mul_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:52:22.555141+00:00
-- url     : https://prove2.me/theorems/63695e89-f1d2-5052-ac59-22b5563ecc6b
-- title:
--   Sep Real: inv mul of mem
-- statement:
--   The Sep Real construction uses the inv mul of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryStabiliserEmbeddingNormLaws.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryStabiliserEmbeddingNormLaws.lean#L103-L105

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}

theorem GlobalTheory.SepReal.inv_mul_of_mem {m : ℕ} {ε : Fin m → Bool} {g : Mat m} (hg : g ∈ UJset ε) : g⁻¹ * g = 1 := by sorry
