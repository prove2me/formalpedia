-- Prove2me | Theorems.hex_d5.hex_8d.Thm_P2M_GlobalTheory_T_isSSRep_of_trace_nondegenerate__c82afa341741
-- name    : P2M_GlobalTheory_T_isSSRep_of_trace_nondegenerate__c82afa341741
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:13.323914+00:00
-- url     : https://prove2.me/theorems/d58d74fb-b4fc-5fa6-ba9f-9d5bc62abec7
-- title:
--   P2 M Global Theory T is SSRep of trace nondegenerate  c82afa341741: P2 M Global Theory T is SSRep of trace nondegenerate  c82afa341741
-- statement:
--   The P2 M Global Theory T is SSRep of trace nondegenerate  c82afa341741 construction uses the P2 M Global Theory T is SSRep of trace nondegenerate  c82afa341741 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsSSRepOfTraceNondegenerateStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsSSRepOfTraceNondegenerateStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerate
import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_34.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isSSRep_of_trace_nondegenerate__c82afa341741 : ∀ (Γ K : Type) [Group Γ] [Field K] (a : ℕ) (ρ : Γ →* GL (Fin a) K), (∀ x ∈ Submodule.span K (Set.range fun g => ((ρ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)), (∀ g, (x * ((ρ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)).trace = 0) → x = 0) → IsSSRep ρ := by sorry

alias «GlobalTheory».«T».«isSSRep_of_trace_nondegenerate'» := P2M_GlobalTheory_T_isSSRep_of_trace_nondegenerate__c82afa341741
