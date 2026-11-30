-- Prove2me | Theorems.hex_ce.hex_0e.Thm_P2M_GlobalTheory_T_contracts_of_iso_directSum__6f69f5435ee5
-- name    : P2M_GlobalTheory_T_contracts_of_iso_directSum__6f69f5435ee5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:18:40.442254+00:00
-- url     : https://prove2.me/theorems/ce0e331f-e7aa-4af0-b83e-2930f442c381
-- title:
--   P2 M Global Theory T contracts of iso direct Sum  6f69f5435ee5: P2 M Global Theory T contracts of iso direct Sum  6f69f5435ee5
-- statement:
--   The P2 M Global Theory T contracts of iso direct Sum  6f69f5435ee5 construction uses the P2 M Global Theory T contracts of iso direct Sum  6f69f5435ee5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContractsOfIsoDirectSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContractsOfIsoDirectSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsOfIsoDirectSum
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_fe.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsOfIsoDirectSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_contracts_of_iso_directSum__6f69f5435ee5 : ∀ (H G I F V : Type) [Monoid H] [Monoid G] [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V] (A B : I → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)] (a : ∀ i, Representation ℂ H (A i)) (b : ∀ i, Representation ℂ G (B i)) (φ : Representation ℂ (H × G) F) (σ : Representation ℂ H V) (i₀ : I), Iso (Representation.directSum fun i => Representation.tprod ((a i).comp (MonoidHom.fst H G)) ((b i).comp (MonoidHom.snd H G))) φ → (∀ i, i ≠ i₀ → invFun ((a i).tprod σ) = ⊥) → Module.finrank ℂ (invFun ((a i₀).tprod σ)) = 1 → Contracts φ σ (b i₀) := by sorry

alias «GlobalTheory».«T».«contracts_of_iso_directSum'» := P2M_GlobalTheory_T_contracts_of_iso_directSum__6f69f5435ee5
