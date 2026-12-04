-- Prove2me | Theorems.hex_d7.hex_6a.Thm_GroundTheory_Automorphic_GJGlobal_continuous_finMat_coe
-- name    : GroundTheory.Automorphic.GJGlobal.continuous_finMat_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:19:17.662529+00:00
-- url     : https://prove2.me/theorems/d76a3e4a-efec-5fe9-95dd-b1bea6a81ae9
-- title:
--   GJGlobal: continuous fin Mat coe
-- statement:
--   The GJGlobal construction uses the continuous fin Mat coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeBounds.lean#L56-L58

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.continuous_finMat_coe : Continuous fun g : AdelicGLn.AdelicGL K n =>
    finMat (g : Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry
