-- Prove2me | Theorems.hex_c7.hex_f4.Thm_GlobalTheory_MassTor_mem_closure_cpt_iff
-- name    : GlobalTheory.MassTor.mem_closure_cpt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:40:18.084545+00:00
-- url     : https://prove2.me/theorems/c7f430ad-f1e6-5c23-b892-8622fd9573a4
-- title:
--   Mass Tor: mem closure cpt iff
-- statement:
--   The Mass Tor construction uses the mem closure cpt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassEqOfTopEquiv.lean#L47-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassEqOfTopEquiv.lean#L47-L83

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ee.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerMassEqOfTopEquiv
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
open GlobalTheory GlobalTheory.MassTor

theorem GlobalTheory.MassTor.mem_closure_cpt_iff {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] (e : A ≃ₜ* B)
    (a : A) :
    a ∈ Subgroup.closure {s : A | IsCompact (closure (Subgroup.zpowers s : Set A))} ↔
      e a ∈ Subgroup.closure {s : B | IsCompact (closure (Subgroup.zpowers s : Set B))} := by sorry
