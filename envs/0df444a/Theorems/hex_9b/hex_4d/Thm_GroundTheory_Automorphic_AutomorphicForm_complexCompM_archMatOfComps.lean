-- Prove2me | Theorems.hex_9b.hex_4d.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_archMatOfComps
-- name    : GroundTheory.Automorphic.AutomorphicForm.complexCompM_archMatOfComps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:59:38.400756+00:00
-- url     : https://prove2.me/theorems/9b4d418e-ad3c-5e9d-92bd-5d0eeb4a6cdb
-- title:
--   Automorphic Form: complex Comp M arch Mat Of Comps
-- statement:
--   The Automorphic Form construction uses the complex Comp M arch Mat Of Comps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchPolar.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchPolar.lean#L77-L82

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_6d.hex_51.Def_GroundTheory_AutomorphicForms_RealGroupsPolar
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.complexCompM_archMatOfComps
    (Yr : {w : InfinitePlace K // IsReal w} → Matrix (Fin n) (Fin n) ℝ)
    (Yc : {w : InfinitePlace K // IsComplex w} → Matrix (Fin n) (Fin n) ℂ)
    (v : {w : InfinitePlace K // IsComplex w}) : complexCompM v (archMatOfComps Yr Yc) = Yc v := by sorry
