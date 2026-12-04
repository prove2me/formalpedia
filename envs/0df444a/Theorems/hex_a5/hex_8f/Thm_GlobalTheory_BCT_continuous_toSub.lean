-- Prove2me | Theorems.hex_a5.hex_8f.Thm_GlobalTheory_BCT_continuous_toSub
-- name    : GlobalTheory.BCT.continuous_toSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:36:17.606904+00:00
-- url     : https://prove2.me/theorems/a58fa260-5326-57d9-8b3e-26edb0faa7d5
-- title:
--   BCT: continuous to Sub
-- statement:
--   The BCT construction uses the continuous to Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUnitaryLocalComponentToLocalUnitaryGro.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousUnitaryLocalComponentToLocalUnitaryGro.lean#L21-L26

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_fd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUnStatement
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryLocalComponentToLocalUnitaryGro
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT

theorem GlobalTheory.BCT.continuous_toSub {X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G] (H : Subgroup G) {f : X → G}
    (hf : Continuous f) (hH : ∀ x, f x ∈ H) : Continuous (fun x => toSub H (f x)) := by sorry
