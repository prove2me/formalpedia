-- Prove2me | Theorems.hex_96.hex_81.Thm_GlobalTheory_LFun_HasSatU_exists_vec
-- name    : GlobalTheory.LFun.HasSatU.exists_vec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:59:11.626123+00:00
-- url     : https://prove2.me/theorems/96819acb-3bc9-4390-a0b2-6c92e41ad4d7
-- title:
--   Has Sat U: exists vec
-- statement:
--   The Has Sat U construction uses the exists vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L229-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L229-L231

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ϖ ϖ' : L} {q : ℕ} {ρ : Representation ℂ (GU σ n) V} {x : V} {α : Fin (n / 2) → ℂˣ}

theorem GlobalTheory.LFun.HasSatU.exists_vec (h : HasSatU ϖ q ρ α) : ∃ x, IsSatVecU ϖ q ρ x α := by sorry
