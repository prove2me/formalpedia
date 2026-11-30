-- Prove2me | Theorems.hex_96.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_sub__e4f87701593f
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_sub__e4f87701593f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:41.824949+00:00
-- url     : https://prove2.me/theorems/967503d9-4029-5d6c-a7cc-07b126686de1
-- title:
--   P2 M Global Theory Companion Theory Ar BT Translate Eq val At sub  e4f87701593f: P2 M Global Theory Companion Theory Ar BT Translate Eq val At sub  e4f87701593f
-- statement:
--   The P2 M Global Theory Companion Theory Ar BT Translate Eq val At sub  e4f87701593f construction uses the P2 M Global Theory Companion Theory Ar BT Translate Eq val At sub  e4f87701593f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsTensorOrderOfCover.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsTensorOrderOfCover.lean#L235-L237

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]

theorem P2M_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_sub__e4f87701593f {B : Type} [CommRing B] {X : Scheme.{0}} (x : Spec (CommRingCat.of B) ⟶ X)
    (a b : Γ(X, ⊤)) : valAt x ⊤ le_top (a - b) = valAt x ⊤ le_top a - valAt x ⊤ le_top b := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«BT».«TranslateEq».«valAt_sub'» := P2M_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_valAt_sub__e4f87701593f
