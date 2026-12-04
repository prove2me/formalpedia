-- Prove2me | Theorems.hex_99.hex_2d.Thm_GlobalTheory_OpenPr_isOpen_prX
-- name    : GlobalTheory.OpenPr.isOpen_prX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:13:44.715482+00:00
-- url     : https://prove2.me/theorems/992d4ebe-f3ae-50a4-b63c-18c8d469a5ca
-- title:
--   Open Pr: is Open pr X
-- statement:
--   The Open Pr construction uses the is Open pr X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsOpenMirabolicProjectionToGL.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsOpenMirabolicProjectionToGL.lean#L18-L29

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_e8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsOpenMirabolicProjectionToGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
open GlobalTheory GlobalTheory.OpenPr

theorem GlobalTheory.OpenPr.isOpen_prX : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {A : Type} [Fintype A] [DecidableEq A] {c : ℕ} (Ck : Subgroup (GL (A ⊕ Fin c) k)) (O : Set (GL (A ⊕ Fin c) k)), IsOpen O → (1 : GL (A ⊕ Fin c) k) ∈ O → (∀ z ∈ R k A c 1, z ∈ O → z ∈ Ck) → IsOpen (prX Ck : Set (GL A k)) := by sorry
