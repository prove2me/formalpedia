-- Prove2me | Theorems.hex_84.hex_71.Thm_GlobalTheory_IwFn_mem_sList
-- name    : GlobalTheory.IwFn.mem_sList
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:46:42.744169+00:00
-- url     : https://prove2.me/theorems/8471dc2d-ffdc-5840-b9f2-244fff8c1501
-- title:
--   Iw Fn: mem s List
-- statement:
--   The Iw Fn construction uses the mem s List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IwahoriAdmissibleSet.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IwahoriAdmissibleSet.lean#L38-L39

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolCuspLevDeltaNeBot
import Definitions.hex_76.hex_17.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IwahoriAdmissibleSet
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.TfJl ValuativeRel Matrix
open GlobalTheory GlobalTheory.IwFn
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a : ℕ}

theorem GlobalTheory.IwFn.mem_sList {S : Finset (Fin a)} {c : Fin a} : c ∈ sList S ↔ c ∈ S := by sorry
