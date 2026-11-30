-- Prove2me | Theorems.hex_d5.hex_fb.Thm_Formalism_FourierDecayAlt_P_PBC_offdiag_bound
-- name    : Formalism.FourierDecayAlt.P.PBC.offdiag_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:16:23.542767+00:00
-- url     : https://prove2.me/theorems/d5fbd3d8-767b-50f8-8fcf-7e2fbd3ddd10
-- title:
--   PBC: offdiag bound
-- statement:
--   The PBC construction uses the offdiag bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCLoc.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCLoc.lean#L68-L88

import Definitions.hex_2c.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStep
import Definitions.hex_fb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLat
import Definitions.hex_30.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCBlk
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Definitions.hex_64.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.PBC.offdiag_bound {Z : Type} (w : Z → Z → ℂ) (a b : Z → Z → ℂ) (p : Z) (Y : Finset Z) (hp : p ∈ Y)
    (hB : KB.BlockPSD Y Y a w b) (Ba Bb : ℝ) (ha : (a p p).re ≤ Ba) (hb : (b p p).re ≤ Bb) :
    ‖w p p‖ ^ 2 ≤ Ba * Bb := by sorry
