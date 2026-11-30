-- Prove2me | Theorems.hex_c7.hex_c2.Thm_GlobalTheory_Shares_BasisVals_SameLin_indep_mod
-- name    : GlobalTheory.Shares.BasisVals.SameLin.indep_mod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:00:36.338127+00:00
-- url     : https://prove2.me/theorems/c7c27511-a5f2-559a-ac7b-84b50c1714d6
-- title:
--   Same Lin: indep mod
-- statement:
--   The Same Lin construction uses the indep mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InBasisIffPointValuesLinearIndependentSpan.lean#L29-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InBasisIffPointValuesLinearIndependentSpan.lean#L29-L64

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.BasisVals
variable {K K' V V' Q : Type} [Field K] [Field K'] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K' V']

theorem GlobalTheory.Shares.BasisVals.SameLin.indep_mod {W : Q → Prop} {f : Q → V} {g : Q → V'} (h : SameLin K K' W f g) {n : ℕ} {ι : Type}
    [Fintype ι] (a : Fin n → Q) (b : ι → Q) (ha : ∀ i, W (a i)) (hb : ∀ i, W (b i))
    (hi : ∀ c : Fin n → K, ∑ i, c i • f (a i) ∈ Submodule.span K (Set.range fun i => f (b i)) → ∀ i, c i = 0)
    (c : Fin n → K') (hc : ∑ i, c i • g (a i) ∈ Submodule.span K' (Set.range fun i => g (b i))) : ∀ i, c i = 0 := by sorry
