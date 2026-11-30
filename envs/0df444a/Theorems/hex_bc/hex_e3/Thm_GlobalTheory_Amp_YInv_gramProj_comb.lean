-- Prove2me | Theorems.hex_bc.hex_e3.Thm_GlobalTheory_Amp_YInv_gramProj_comb
-- name    : GlobalTheory.Amp.YInv.gramProj_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:13:46.191372+00:00
-- url     : https://prove2.me/theorems/bce3ee86-e03d-58f9-b089-27b2a7ad1841
-- title:
--   YInv: gram Proj comb
-- statement:
--   The YInv construction uses the gram Proj comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L22-L31

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv

theorem GlobalTheory.Amp.YInv.gramProj_comb {n r : ℕ} (P : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (v : Fin r → Fin n → ℂ)
    (U : Matrix (Fin r) (Fin r) ℂ) (hU : U.det = 1) :
    gramProj P (fun a => ∑ b, U b a • v b) = gramProj P v := by sorry
