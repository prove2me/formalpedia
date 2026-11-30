-- Prove2me | Theorems.hex_6a.hex_5c.Thm_GroundTheory_Automorphic_Parabolic_supportedIn_univ
-- name    : GroundTheory.Automorphic.Parabolic.supportedIn_univ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:24:07.50841+00:00
-- url     : https://prove2.me/theorems/6a5cfe21-30ae-45d1-9fef-c6a8b27eb4d0
-- title:
--   Parabolic: supported In univ
-- statement:
--   The Parabolic construction uses the supported In univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaFiltration.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaFiltration.lean#L215-L218

import Mathlib
import Definitions.hex_06.hex_3c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCells
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Definitions.hex_6d.hex_71.Def_GroundTheory_AutomorphicForms_GeometricLemmaFiltration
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
open Matrix Iwasawa Topology Set DoubleCoset
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β : Fin n → ℕ} (γ : Fin n → ℕ)
  {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)
variable {σ}

theorem GroundTheory.Automorphic.Parabolic.supportedIn_univ : supportedIn σ (univ : Set (GL (Fin n) F)) = ⊤ := by sorry
