-- Prove2me | Theorems.hex_ad.hex_fd.Thm_UpperTheory_V_Z_Sym_Wt_symPowTrace_eq_sum_coeff
-- name    : UpperTheory.V.Z.Sym.Wt.symPowTrace_eq_sum_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:10:05.485312+00:00
-- url     : https://prove2.me/theorems/adfd6413-57a5-5b76-a420-b86042371c04
-- title:
--   Wt: sym Pow Trace eq sum coeff
-- statement:
--   The Wt construction uses the sym Pow Trace eq sum coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/MemHomogeneousExponentsOneBlock.lean#L161-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/MemHomogeneousExponentsOneBlock.lean#L161-L163

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}

theorem UpperTheory.V.Z.Sym.Wt.symPowTrace_eq_sum_coeff (n : ℕ) (g : GL (Fin d) ℂ) :
    tr1 d n g = ∑ m ∈ deg1 d n, coeff m (sbs (fun _ : Unit => g) (monomial m 1)) := by sorry
