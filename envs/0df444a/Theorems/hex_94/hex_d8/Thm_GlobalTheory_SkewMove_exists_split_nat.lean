-- Prove2me | Theorems.hex_94.hex_d8.Thm_GlobalTheory_SkewMove_exists_split_nat
-- name    : GlobalTheory.SkewMove.exists_split_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:55:30.859695+00:00
-- url     : https://prove2.me/theorems/94d8a19e-ec93-5a9a-8a42-92699b897627
-- title:
--   Skew Move: exists split nat
-- statement:
--   The Skew Move construction uses the exists split nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitSupportedUnitaryMovingToSelfDualSkewL.lean#L41-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitSupportedUnitaryMovingToSelfDualSkewL.lean#L41-L73

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_53.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewL
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SkewMove
variable {D : D7}
open Classical

theorem GlobalTheory.SkewMove.exists_split_nat (𝔪 : Ideal (𝓞 D.host.E)) (h𝔪 : 𝔪 ≠ ⊥) (hcop : IsCoprime 𝔪 (D.host.conj • 𝔪)) :
    ∃ ns ni : ℕ, 0 < ns ∧ ((ns * ni : ℕ) : 𝓞 D.host.E) ∈ 𝔪 ∧ (∀ q : ℕ, q.Prime → InertQ D q → Nat.Coprime ns q) ∧
      ∃ b ∈ 𝔪, ∃ r : 𝓞 D.host.E, b + (ni : 𝓞 D.host.E) * r = 1 := by sorry
