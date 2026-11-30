-- Prove2me | Theorems.hex_7e.hex_6f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaGramMatrix_ThetaGramPositiveScalar_norm_sq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaGramMatrix.ThetaGramPositiveScalar.norm_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:31.469072+00:00
-- url     : https://prove2.me/theorems/7e6f3315-c847-4ec7-bf0b-b41a9ff9386b
-- title:
--   Theta Gram Positive Scalar: norm sq
-- statement:
--   The Theta Gram Positive Scalar construction uses the norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/ThetaGramMatrix.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/ThetaGramMatrix.lean#L19-L31

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_c4.hex_a3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaGramMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaGramMatrix
open Formalism.BasicNotions Formalism.MainNotions.N

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaGramMatrix.ThetaGramPositiveScalar.norm_sq {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
    {N : NData R H what₂} {A : NAut N} (h : ThetaGramPositiveScalar N A) (i : N.Loc) (σ : what₂.FT)
    (f : what₂.Mj (N.j i)) (hf : f ∈ what₂.isot (N.j i) σ) :
    ‖what₂.thetaT (N.mu i) (N.j i) f‖ ^ 2 = what₂.lamP (N.mu i) (N.j i) σ * ‖f‖ ^ 2 := by sorry
