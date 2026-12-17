-- Prove2me | Theorems.hex_62.hex_f8.Thm_GlobalTheory_HodgeLocGeo_Pointwise_adaptedGram_smul_quotGram_eq_wLine
-- name    : GlobalTheory.HodgeLocGeo.Pointwise.adaptedGram_smul_quotGram_eq_wLine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:03:38.125478+00:00
-- url     : https://prove2.me/theorems/62f80859-4088-51e0-95b8-4349fd3e2f4a
-- title:
--   Pointwise: adapted Gram smul quot Gram eq w Line
-- statement:
--   The Pointwise construction uses the adapted Gram smul quot Gram eq w Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L46-L53

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRevStatement
import Definitions.hex_85.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSqStatement
import Definitions.hex_63.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotientStatement
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBounds
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
noncomputable section
open GlobalTheory GlobalTheory.HodgeLocGeo GlobalTheory.HodgeLocGeo.Pointwise

theorem GlobalTheory.HodgeLocGeo.Pointwise.adaptedGram_smul_quotGram_eq_wLine {ι : Type} [Fintype ι] {j q : ℕ} (c : ℝ)
    (G : (ι → ℂ) → Matrix (Fin j) (Fin j) ℂ) (Z : (ι → ℂ) → Matrix (Fin j) (Fin q) ℂ) (v : ι → ℂ)
    (hQ : GlobalTheory.HermFrame.quotGram (modelHodgeGram (Z v)) = (1 - (Z v).map (starRingEnd ℂ) * (Z v)ᵀ)⁻¹) :
    GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.adaptedGram (fun x => (c : ℂ) • GlobalTheory.HermFrame.quotGram (modelHodgeGram (Z x))) id
      (fun x => (G x)ᵀ) v = wLine c (G v) (Z v) := by sorry
