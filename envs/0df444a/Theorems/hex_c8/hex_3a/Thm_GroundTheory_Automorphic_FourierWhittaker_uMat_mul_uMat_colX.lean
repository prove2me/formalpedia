-- Prove2me | Theorems.hex_c8.hex_3a.Thm_GroundTheory_Automorphic_FourierWhittaker_uMat_mul_uMat_colX
-- name    : GroundTheory.Automorphic.FourierWhittaker.uMat_mul_uMat_colX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:06:58.435879+00:00
-- url     : https://prove2.me/theorems/c83a34ce-86f9-56fc-9ea6-966b49f192ae
-- title:
--   Fourier Whittaker: u Mat mul u Mat col X
-- statement:
--   The Fourier Whittaker construction uses the u Mat mul u Mat col X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L100-L103

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {n : ℕ} {R : Type*} [CommRing R]

theorem GroundTheory.Automorphic.FourierWhittaker.uMat_mul_uMat_colX {k : ℕ} {Y : Pos n → R} (hY : ∀ p : Pos n, p.1.2.val ≤ k → Y p = 0)
    (x : Fin k → R) : uMat Y * uMat (colX k x) = uMat (Y + colX k x) := by sorry
