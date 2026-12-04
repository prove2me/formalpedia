-- Prove2me | Theorems.hex_48.hex_f6.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_rvsmul
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_rvsmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:44:51.111513+00:00
-- url     : https://prove2.me/theorems/48f6040e-b50f-5cd9-a039-bd78a270d80f
-- title:
--   Class Frame OO2 Aux: w Coord rvsmul
-- statement:
--   The Class Frame OO2 Aux construction uses the w Coord rvsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L243-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L243-L246

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
variable (u u' : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F)

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_rvsmul {k : ℕ} (wb : Fin k → Fin X.B.I.n → ℂ) (c : X.B.I.E) (x : Fin X.B.I.n → X.B.I.E) :
    X.B.I.φ v c • Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) wb (rv X.B.I v x) =
      Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) wb (rv X.B.I v (c • x)) := by sorry
