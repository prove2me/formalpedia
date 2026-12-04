-- Prove2me | Theorems.hex_a3.hex_01.Thm_GlobalTheory_CommonQuot_le_max_or_top
-- name    : GlobalTheory.CommonQuot.le_max_or_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:43:41.581668+00:00
-- url     : https://prove2.me/theorems/a301d22a-00b6-5129-ba24-f97145df4800
-- title:
--   Common Quot: le max or top
-- statement:
--   The Common Quot construction uses the le max or top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L322-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L322-L327

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}

theorem GlobalTheory.CommonQuot.le_max_or_top {X : GKMod p q} {x0 : X.V} (hgen : genSub X.act {x0} = ⊤)
    {U : Submodule ℂ X.V} (hU : ∀ Z, ∀ y ∈ U, X.act Z y ∈ U) : U ≤ maxSub X x0 ∨ U = ⊤ := by sorry
