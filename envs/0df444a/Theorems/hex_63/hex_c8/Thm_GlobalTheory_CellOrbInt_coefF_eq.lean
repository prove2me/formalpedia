-- Prove2me | Theorems.hex_63.hex_c8.Thm_GlobalTheory_CellOrbInt_coefF_eq
-- name    : GlobalTheory.CellOrbInt.coefF_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:03:40.74613+00:00
-- url     : https://prove2.me/theorems/63c85035-d758-5208-82f7-50c87dc526c5
-- title:
--   Cell Orb Int: coef F eq
-- statement:
--   The Cell Orb Int construction uses the coef F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CellDataSupport.lean#L163-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CellDataSupport.lean#L163-L168

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_4d.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaContOn
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNonneg
import Definitions.hex_53.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgue
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellOrbInt
variable {k r : ℕ}

theorem GlobalTheory.CellOrbInt.coefF_eq (L : LocBessel k r) (v v' : L.Hs) (ξ : L.Wp) (ξ' : L.Wq)
    (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    coefF L v v' ξ ξ' g = ⟪v, L.σ g v'⟫_ℂ • (innerSL ℂ ξ').smulRight ξ := by sorry
