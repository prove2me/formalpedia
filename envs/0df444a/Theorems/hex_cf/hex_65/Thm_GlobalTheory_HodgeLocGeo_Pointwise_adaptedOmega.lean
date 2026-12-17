-- Prove2me | Theorems.hex_cf.hex_65.Thm_GlobalTheory_HodgeLocGeo_Pointwise_adaptedOmega
-- name    : GlobalTheory.HodgeLocGeo.Pointwise.adaptedOmega
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:20:43.550785+00:00
-- url     : https://prove2.me/theorems/cf65da49-b69d-5ca3-a83e-cfb3f41ae4bc
-- title:
--   Pointwise: adapted Omega
-- statement:
--   The Pointwise construction uses the adapted Omega property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L62-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L62-L99

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRevStatement
import Definitions.hex_85.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSqStatement
import Definitions.hex_63.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotientStatement
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBounds
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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

theorem GlobalTheory.HodgeLocGeo.Pointwise.adaptedOmega {q : ℕ} (c : ℝ) (hc : 0 < c) (G : Matrix (Fin q) (Fin q) ℂ) (hG : IsUnit G.det)
    (Y : Matrix (Fin q) (Fin q) ℂ) (hY : Y.PosDef) :
    (((G.submatrix Fin.rev id)⁻¹)ᵀ * ((((c)⁻¹ : ℝ) : ℂ) • Y) * ((G.submatrix Fin.rev id)⁻¹)ᴴᵀ).PosDef ∧
    ((((G.submatrix Fin.rev id)⁻¹)ᵀ * ((((c)⁻¹ : ℝ) : ℂ) • Y) * ((G.submatrix Fin.rev id)⁻¹)ᴴᵀ)⁻¹)ᵀ.submatrix
      Fin.rev Fin.rev = (c : ℂ) • (G * (Yᵀ)⁻¹ * Gᴴ) := by sorry
