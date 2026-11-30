-- Prove2me | Theorems.hex_8a.hex_f9.Thm_GlobalTheory_SUCount_isSA_toAd
-- name    : GlobalTheory.SUCount.isSA_toAd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:36:12.750132+00:00
-- url     : https://prove2.me/theorems/8af98f15-53b0-531b-a7b8-9f3244458482
-- title:
--   SUCount: is SA to Ad
-- statement:
--   The SUCount construction uses the is SA to Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SignatureUnitaryLatticeFamily.lean#L161-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SignatureUnitaryLatticeFamily.lean#L161-L163

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeRealCompletion
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceIffCompletion
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitary
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUCount
open GlobalTheory.UCls.Model GlobalTheory.SUVol.TamModel
open scoped Pointwise nonZeroDivisors TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SUCount.isSA_toAd {G : Matrix (Fin r) (Fin r) E} {γ : GL (Fin r) E} (h : γ ∈ ratSU G) :
    IsSA G (ratM (maximalRealSubfield E) (γ : Matrix (Fin r) (Fin r) E)) := by sorry
