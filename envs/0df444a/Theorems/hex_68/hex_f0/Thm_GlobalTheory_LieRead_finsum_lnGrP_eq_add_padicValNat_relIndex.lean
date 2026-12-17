-- Prove2me | Theorems.hex_68.hex_f0.Thm_GlobalTheory_LieRead_finsum_lnGrP_eq_add_padicValNat_relIndex
-- name    : GlobalTheory.LieRead.finsum_lnGrP_eq_add_padicValNat_relIndex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:40:31.484764+00:00
-- url     : https://prove2.me/theorems/68f08c39-f4c9-503b-ad3c-1a79a400c8f4
-- title:
--   Lie Read: finsum ln Gr P eq add padic Val Nat rel Index
-- statement:
--   The Lie Read construction uses the finsum ln Gr P eq add padic Val Nat rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDegreeAdelicSum.lean#L26-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDegreeAdelicSum.lean#L26-L50

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_07.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasisStatement
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSumStatement
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDetStatement
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticePrimeToPBasisStatement
import Definitions.hex_11.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingCompareStatement
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormulaStatement
import Definitions.hex_ad.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLogStatement
import Definitions.hex_4e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDegreeAdelicSum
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
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieRead

theorem GlobalTheory.LieRead.finsum_lnGrP_eq_add_padicValNat_relIndex : ∀ (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime]
    (L L' : Submodule (𝓞 K) (Fin g → K)), Full L → Full L' → L ≤ L' →
    ∑ᶠ j : K →+* ℂ_[p], ∑ k : Fin g, lnGrP p j L k =
      ∑ᶠ j : K →+* ℂ_[p], ∑ k : Fin g, lnGrP p j L' k +
        (padicValNat p (L.toAddSubgroup.relIndex L'.toAddSubgroup) : ℝ) * Real.log p := by sorry
