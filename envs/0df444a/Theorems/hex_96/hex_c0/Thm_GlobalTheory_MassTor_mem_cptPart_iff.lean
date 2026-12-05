-- Prove2me | Theorems.hex_96.hex_c0.Thm_GlobalTheory_MassTor_mem_cptPart_iff
-- name    : GlobalTheory.MassTor.mem_cptPart_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:42:04.52501+00:00
-- url     : https://prove2.me/theorems/96c0971c-23d5-576d-b700-0a5383395bb3
-- title:
--   Mass Tor: mem cpt Part iff
-- statement:
--   The Mass Tor construction uses the mem cpt Part iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassEqOfTopEquiv.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassEqOfTopEquiv.lean#L36-L43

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

theorem GlobalTheory.MassTor.mem_cptPart_iff {T : Subgroup G} (hT : IsClosed (T : Set G)) (t : T) :
    (t : G) ∈ cptPart T ↔ t ∈ Subgroup.closure {s : T | IsCompact (closure (Subgroup.zpowers s : Set T))} := by sorry
