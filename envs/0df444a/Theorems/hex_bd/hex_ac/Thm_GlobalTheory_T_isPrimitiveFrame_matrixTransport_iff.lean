-- Prove2me | Theorems.hex_bd.hex_ac.Thm_GlobalTheory_T_isPrimitiveFrame_matrixTransport_iff
-- name    : GlobalTheory.T.isPrimitiveFrame_matrixTransport_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:29:31.491596+00:00
-- url     : https://prove2.me/theorems/bdacfab5-dd9f-592b-b15d-2f2f261b3b30
-- title:
--   T: is Primitive Frame matrix Transport iff
-- statement:
--   The T construction uses the is Primitive Frame matrix Transport iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveFrameMatrixTransportIffStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPrimitiveFrameMatrixTransportIffStatement.lean#L11-L12

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveFrameMatrixTransportIff
import Mathlib
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComplEquivSymm
import Definitions.hex_65.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveFrameMatrixTransportIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitFlip GlobalTheory.FlipMatch GlobalTheory.FlipMatch.FieldTransport GlobalTheory.PureMatch.Transport
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPrimitiveFrame_matrixTransport_iff : ∀ {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] {j : k ≃+* k'} {A D A₂ D₂ : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype A₂] [DecidableEq A₂] [Fintype D₂] [DecidableEq D₂], IsLocIso j → ∀ (rA : A₂ ≃ A) (cD : D₂ ≃ D) {Λ : Submodule 𝒪[k] (D → k)} {Λ₂ : Submodule 𝒪[k'] (D₂ → k')}, LatCorr j cD Λ Λ₂ → ∀ (Z : Matrix A D k), IsPrimFrame Λ₂ (trM j rA cD Z) ↔ IsPrimFrame Λ Z := by sorry
