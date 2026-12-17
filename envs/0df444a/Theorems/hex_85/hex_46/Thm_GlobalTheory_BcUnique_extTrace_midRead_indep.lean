-- Prove2me | Theorems.hex_85.hex_46.Thm_GlobalTheory_BcUnique_extTrace_midRead_indep
-- name    : GlobalTheory.BcUnique.extTrace_midRead_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:06:19.551544+00:00
-- url     : https://prove2.me/theorems/85464c31-2b37-5b81-82bd-f2de61fa87e7
-- title:
--   Bc Unique: ext Trace mid Read indep
-- statement:
--   The Bc Unique construction uses the ext Trace mid Read indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormReal.lean#L59-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormReal.lean#L59-L76

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
import Definitions.hex_ef.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnExtTrace
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_6f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormReal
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
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}

theorem GlobalTheory.BcUnique.extTrace_midRead_indep (T : HermSeq A r s) (a b : T.κ) (i : A.ι) {v : V n}
    (hv : v ∈ frmSet T a i ∩ frmSet T b i) : extTrace (midRead T a i) v = extTrace (midRead T b i) v := by sorry
