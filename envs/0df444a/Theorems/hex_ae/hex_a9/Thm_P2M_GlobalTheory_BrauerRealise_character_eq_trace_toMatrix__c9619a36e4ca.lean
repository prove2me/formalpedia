-- Prove2me | Theorems.hex_ae.hex_a9.Thm_P2M_GlobalTheory_BrauerRealise_character_eq_trace_toMatrix__c9619a36e4ca
-- name    : P2M_GlobalTheory_BrauerRealise_character_eq_trace_toMatrix__c9619a36e4ca
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:28:30.022155+00:00
-- url     : https://prove2.me/theorems/aea91041-6518-45a8-9a4d-9f54478f7a6c
-- title:
--   P2 M Global Theory Brauer Realise character eq trace to Matrix  c9619a36e4ca: P2 M Global Theory Brauer Realise character eq trace to Matrix  c9619a36e4ca
-- statement:
--   The P2 M Global Theory Brauer Realise character eq trace to Matrix  c9619a36e4ca construction uses the P2 M Global Theory Brauer Realise character eq trace to Matrix  c9619a36e4ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharRealiseOfPrimitiveRootCard.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharRealiseOfPrimitiveRootCard.lean#L85-L88

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharOfIsPrimitiveRoot
import Definitions.hex_6a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharRealiseOfPrimitiveRootCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.BrauerRealise
variable {G : Type} [Group G] [Fintype G]

theorem P2M_GlobalTheory_BrauerRealise_character_eq_trace_toMatrix__c9619a36e4ca {k : Type} [Field k] {n : ℕ} (ρ : Representation k G (Fin n → k)) (g : G) :
    ρ.character g = Matrix.trace (LinearMap.toMatrix' (ρ g)) := by sorry

alias «GlobalTheory».«BrauerRealise».«character_eq_trace_toMatrix'» := P2M_GlobalTheory_BrauerRealise_character_eq_trace_toMatrix__c9619a36e4ca
