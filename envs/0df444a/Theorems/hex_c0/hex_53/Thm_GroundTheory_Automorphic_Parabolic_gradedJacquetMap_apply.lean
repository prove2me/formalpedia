-- Prove2me | Theorems.hex_c0.hex_53.Thm_GroundTheory_Automorphic_Parabolic_gradedJacquetMap_apply
-- name    : GroundTheory.Automorphic.Parabolic.gradedJacquetMap_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:45:46.888341+00:00
-- url     : https://prove2.me/theorems/c05341cf-fb58-4990-83a0-abbc814f1b9a
-- title:
--   Parabolic: graded Jacquet Map apply
-- statement:
--   The Parabolic construction uses the graded Jacquet Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaGraded.lean#L190-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaGraded.lean#L190-L194

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_a1.hex_bc.Def_GroundTheory_AutomorphicForms_GeometricLemmaGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
  {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)
variable {Y : Set (GL (Fin n) F)} (hYo : IsOpen Y)
  (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ))
  (hYQ : ∀ g ∈ Y, ∀ q ∈ blockUpper F n γ, g * q ∈ Y)

theorem GroundTheory.Automorphic.Parabolic.gradedJacquetMap_apply (f : supportedIn σ Y) :
    gradedJacquetMap γ w σ hYo hCY hYQ (jacquetSupported γ σ Y f) =
      cellJacquetMap γ w σ hYo hCY f := by sorry
