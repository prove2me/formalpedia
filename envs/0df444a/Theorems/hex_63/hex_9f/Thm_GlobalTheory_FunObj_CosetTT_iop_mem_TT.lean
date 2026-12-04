-- Prove2me | Theorems.hex_63.hex_9f.Thm_GlobalTheory_FunObj_CosetTT_iop_mem_TT
-- name    : GlobalTheory.FunObj.CosetTT.iop_mem_TT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:38:19.003058+00:00
-- url     : https://prove2.me/theorems/639f8fa5-bb09-5e40-8ed3-6b4c1e90762a
-- title:
--   Coset TT: iop mem TT
-- statement:
--   The Coset TT construction uses the iop mem TT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitBlockCosetThetaVectorMemThetaFunctions.lean#L132-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitBlockCosetThetaVectorMemThetaFunctions.lean#L132-L157

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_0e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosure
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetThetaVectorMemThetaFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open scoped nonZeroDivisors
open GlobalTheory.InertSign
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.CosetTT
variable {D : D7}

theorem GlobalTheory.FunObj.CosetTT.iop_mem_TT {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hc : Crv D cc δ) {a d : ℕ}
    (B : AddSubgroup (VC D a d)) (hB : ∀ x ∈ B, ∃ M : ℕ, 0 < M ∧ M • x ∈ La0 D (tor0 D cc δ) a d)
    {F : VC D a d → ℂ} (hF : F ∈ TT D (tor0 D cc δ) a d) :
    Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) a d) B F ∈ TT D (tor0 D cc δ) a d := by sorry
