-- Prove2me | Theorems.hex_a7.hex_d4.Thm_GlobalTheory_ChainPts_SysB_RingAct_smul_basis
-- name    : GlobalTheory.ChainPts.SysB.RingAct.smul_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:57:16.500174+00:00
-- url     : https://prove2.me/theorems/a7d45461-67cd-5fae-bd6b-fef7b0361556
-- title:
--   Ring Act: smul basis
-- statement:
--   The Ring Act construction uses the smul basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarSmulDualVec.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarSmulDualVec.lean#L113-L115

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarSmulDualVec
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingAct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}

theorem GlobalTheory.ChainPts.SysB.RingAct.smul_basis {n : ℕ} (b : Module.Basis (Fin n) ℤ Dw.La) (a : 𝓞 E) (i : Fin n) :
    a • b i = ∑ k, actMat b a k i • b k := by sorry
