-- Prove2me | Theorems.hex_86.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaGramMatrix_ThetaGramPositiveScalar_eq_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaGramMatrix.ThetaGramPositiveScalar.eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:59:52.162904+00:00
-- url     : https://prove2.me/theorems/864969f1-080d-43db-9ee4-34192119ed8c
-- title:
--   Theta Gram Positive Scalar: eq zero
-- statement:
--   The Theta Gram Positive Scalar construction uses the eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/ThetaGramMatrix.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/ThetaGramMatrix.lean#L33-L48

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaGramMatrix.ThetaGramPositiveScalar.eq_zero {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
    {N : NData R H what₂} {A : NAut N} (h : ThetaGramPositiveScalar N A) (i : N.Loc) (σ : what₂.FT)
    (f : what₂.Mj (N.j i)) (hf : f ∈ what₂.isot (N.j i) σ)
    (h0 : what₂.thetaT (N.mu i) (N.j i) f = 0) : f = 0 := by sorry
