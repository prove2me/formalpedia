-- Prove2me | Theorems.hex_7f.hex_88.Thm_GlobalTheory_SkewMove_mem_of_gen
-- name    : GlobalTheory.SkewMove.mem_of_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:55:53.393375+00:00
-- url     : https://prove2.me/theorems/7f887a0f-af18-509f-b64a-872394495521
-- title:
--   Skew Move: mem of gen
-- statement:
--   The Skew Move construction uses the mem of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitSupportedUnitaryMovingToSelfDualSkewL.lean#L102-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitSupportedUnitaryMovingToSelfDualSkewL.lean#L102-L125

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_53.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SkewMove
variable {D : D7}

theorem GlobalTheory.SkewMove.mem_of_gen {𝔪 : Ideal (𝓞 D.host.E)} (h𝔪 : 𝔪 ≠ ⊥) {y : (AE D)ˣ} {k : ℕ} {b : Fin k → 𝓞 D.host.E}
    {w : Fin k → AE D} (hb : ∀ i, b i ∈ 𝔪) (hw : ∀ i, w i ∈ OhE D) (hy : (y : AE D) = ∑ i, inc D (b i : D.host.E) * w i)
    {z : D.host.E} (hz : ((y⁻¹ : (AE D)ˣ) : AE D) * inc D z ∈ OhE D) :
    z ∈ ((𝔪 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)) := by sorry
