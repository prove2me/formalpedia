-- Prove2me | Theorems.hex_86.hex_a5.Thm_GroundTheory_Automorphic_GJGlobal_ratMat_apply_snd
-- name    : GroundTheory.Automorphic.GJGlobal.ratMat_apply_snd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:13:58.252843+00:00
-- url     : https://prove2.me/theorems/86a55699-1774-5990-92bd-787a50244583
-- title:
--   GJGlobal: rat Mat apply snd
-- statement:
--   The GJGlobal construction uses the rat Mat apply snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L357-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L357-L359

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.ratMat_apply_snd (ξ : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (ratMat ξ i j).2 = algebraMap K 𝔸ᶠ[K] (ξ i j) := by sorry
