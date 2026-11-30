-- Prove2me | Theorems.hex_69.hex_e7.Thm_GlobalTheory_RadicalAlg_finrank_inf_flag
-- name    : GlobalTheory.RadicalAlg.finrank_inf_flag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:28:09.115049+00:00
-- url     : https://prove2.me/theorems/69e7e8af-ff8e-579d-b12e-c1093521bc79
-- title:
--   Radical Alg: finrank inf flag
-- statement:
--   The Radical Alg construction uses the finrank inf flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L79-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi.lean#L79-L105

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem GlobalTheory.RadicalAlg.finrank_inf_flag (a : ℕ) : ∀ (F : Fin (a + 1) → Submodule K V) (S : Submodule K (V →ₗ[K] V)),
    Monotone F → mapsInto (F 0) ⊥ ≤ S → S ≤ mapsInto (F 0) (F 0) →
    (Module.finrank K ↥(S ⊓ ⨅ i : Fin a, mapsInto (F i.succ) (F i.castSucc)) : ℤ) = Module.finrank K S -
      ∑ i : Fin a, ((Module.finrank K (F i.succ) : ℤ) - Module.finrank K (F i.castSucc)) *
        ((Module.finrank K V : ℤ) - Module.finrank K (F i.castSucc)) := by sorry
