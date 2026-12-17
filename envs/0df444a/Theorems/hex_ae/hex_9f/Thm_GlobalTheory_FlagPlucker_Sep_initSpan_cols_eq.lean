-- Prove2me | Theorems.hex_ae.hex_9f.Thm_GlobalTheory_FlagPlucker_Sep_initSpan_cols_eq
-- name    : GlobalTheory.FlagPlucker.Sep.initSpan_cols_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:15:16.77121+00:00
-- url     : https://prove2.me/theorems/ae9f7a66-5da6-568d-b9f7-8a072788c325
-- title:
--   Sep: init Span cols eq
-- statement:
--   The Sep construction uses the init Span cols eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieFlagEqOfPluckerPointsEqFieldPoints.lean#L19-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieFlagEqOfPluckerPointsEqFieldPoints.lean#L19-L55

import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLBOfFiniteFibres
import Definitions.hex_ef.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmersedByOfLocalCoords
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFlagEqOfPluckerPointsEqFieldPoints
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagPlucker
open GlobalTheory GlobalTheory.FlagPlucker GlobalTheory.FlagPlucker.Sep

theorem GlobalTheory.FlagPlucker.Sep.initSpan_cols_eq {K : Type} [Field K] {n d : ℕ} (P P' : Matrix (Fin n) (Fin d) K)
    (hP : LinearIndependent K (fun j r => P r j))
    (h : ∀ m : Fin d, ∃ u : Kˣ, ∀ r : Fin ((m : ℕ) + 1) → Fin n,
      (P'.submatrix r (Fin.castLE m.2)).det = u * (P.submatrix r (Fin.castLE m.2)).det)
    (i : ℕ) : initSpan K (fun j r => P' r j) i = initSpan K (fun j r => P r j) i := by sorry
