-- Prove2me | Theorems.hex_af.hex_92.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_wCoord_eq_of_perp
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_eq_of_perp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:53:47.208311+00:00
-- url     : https://prove2.me/theorems/af92e70b-2206-5c19-be5f-a6a2767c4a85
-- title:
--   Class Frame OO2 Aux: w Coord eq of perp
-- statement:
--   The Class Frame OO2 Aux construction uses the w Coord eq of perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L168-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L168-L175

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

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.wCoord_eq_of_perp (w : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F) (x y : Fin X.B.I.n → X.B.I.E)
    (h : x - y ∈ WperpE X w) :
    Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr w v) (rv X.B.I v x) =
      Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr w v) (rv X.B.I v y) := by sorry
