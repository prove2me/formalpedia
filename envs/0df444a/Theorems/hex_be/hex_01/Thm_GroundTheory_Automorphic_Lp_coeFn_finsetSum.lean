-- Prove2me | Theorems.hex_be.hex_01.Thm_GroundTheory_Automorphic_Lp_coeFn_finsetSum
-- name    : GroundTheory.Automorphic.Lp.coeFn_finsetSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T01:03:58.561278+00:00
-- url     : https://prove2.me/theorems/be010753-92c1-4a52-ab04-b5bd428d60f9
-- title:
--   Lp: coe Fn finset Sum
-- statement:
--   The Lp construction uses the coe Fn finset Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/KernelTrace.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/KernelTrace.lean#L40-L52

import Mathlib
import Definitions.hex_b4.hex_fb.Def_GroundTheory_AutomorphicForms_TraceStrongLimit
import Definitions.hex_ad.hex_b4.Def_GroundTheory_AutomorphicForms_FinePartition
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Filter Topology Uniformity Set
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal
noncomputable section

theorem GroundTheory.Automorphic.Lp.coeFn_finsetSum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) (F : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, F i) =ᵐ[μ] fun x => ∑ i ∈ s, F i x := by sorry
