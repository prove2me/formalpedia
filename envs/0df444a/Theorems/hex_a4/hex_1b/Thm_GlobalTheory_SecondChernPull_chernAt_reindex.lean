-- Prove2me | Theorems.hex_a4.hex_1b.Thm_GlobalTheory_SecondChernPull_chernAt_reindex
-- name    : GlobalTheory.SecondChernPull.chernAt_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:42:29.032893+00:00
-- url     : https://prove2.me/theorems/a41bec62-d8fb-57d6-b7ec-1eae3816049d
-- title:
--   Second Chern Pull: chern At reindex
-- statement:
--   The Second Chern Pull construction uses the chern At reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernFormPullback.lean#L76-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernFormPullback.lean#L76-L88

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_2f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormOfGramMatrixAtHolomorphicFrameChange
import Definitions.hex_d7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormOfGramMatrixAtCompHolomorphic
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernFormPullback
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.SecondChernPull
open GlobalTheory.CxForm MvPolynomial
variable {n m : ℕ} {r : Type} [Fintype r] [DecidableEq r]

theorem GlobalTheory.SecondChernPull.chernAt_reindex {r' : Type} [Fintype r'] [DecidableEq r'] (e : r' ≃ r)
    {G : V n → Matrix r r ℂ} {G' : V n → Matrix r' r' ℂ} {v : V n}
    (he : G' =ᶠ[𝓝 v] fun u => (G u).submatrix e e) (j : ℕ) : chernAt G' v j = chernAt G v j := by sorry
