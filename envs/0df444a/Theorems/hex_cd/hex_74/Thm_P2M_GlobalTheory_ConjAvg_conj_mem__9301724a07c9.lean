-- Prove2me | Theorems.hex_cd.hex_74.Thm_P2M_GlobalTheory_ConjAvg_conj_mem__9301724a07c9
-- name    : P2M_GlobalTheory_ConjAvg_conj_mem__9301724a07c9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:09:31.541589+00:00
-- url     : https://prove2.me/theorems/cd742622-4856-577f-9265-de1029093d91
-- title:
--   P2 M Global Theory Conj Avg conj mem  9301724a07c9: P2 M Global Theory Conj Avg conj mem  9301724a07c9
-- statement:
--   The P2 M Global Theory Conj Avg conj mem  9301724a07c9 construction uses the P2 M Global Theory Conj Avg conj mem  9301724a07c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOfNotFinite.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOfNotFinite.lean#L69-L71

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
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
open GlobalTheory GlobalTheory.ConjAvg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem P2M_GlobalTheory_ConjAvg_conj_mem__9301724a07c9 {K K' : Subgroup G} (hle : K' ≤ K) (hn : (K'.subgroupOf K).Normal) {j : G} (hj : j ∈ K)
    {k : G} (hk : k ∈ K') : j⁻¹ * k * j ∈ K' := by sorry

alias «GlobalTheory».«ConjAvg».«conj_mem'» := P2M_GlobalTheory_ConjAvg_conj_mem__9301724a07c9
