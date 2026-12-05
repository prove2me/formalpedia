-- Prove2me | Theorems.hex_70.hex_d5.Thm_GlobalTheory_MassTor_isCompact_closure_zpowers_iff
-- name    : GlobalTheory.MassTor.isCompact_closure_zpowers_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:40:42.649103+00:00
-- url     : https://prove2.me/theorems/70d533fd-5a20-55af-8623-2dc9c28e71d6
-- title:
--   Mass Tor: is Compact closure zpowers iff
-- statement:
--   The Mass Tor construction uses the is Compact closure zpowers iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassEqOfTopEquiv.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassEqOfTopEquiv.lean#L13-L19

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
variable {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.MassTor.isCompact_closure_zpowers_iff {T : Subgroup G} (hT : IsClosed (T : Set G)) (t : T) :
    IsCompact (closure (Subgroup.zpowers (t : G) : Set G)) ↔ IsCompact (closure (Subgroup.zpowers t : Set T)) := by sorry
