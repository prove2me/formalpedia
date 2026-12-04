-- Prove2me | Theorems.hex_97.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_ofSum_core
-- name    : ReciprocityTheory.ChartRestriction.DS.G2.cns_ofSum_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T17:20:29.202331+00:00
-- url     : https://prove2.me/theorems/97897718-7d2d-50ea-8485-3fc810c0da9d
-- title:
--   G2: cns of Sum core
-- statement:
--   The G2 construction uses the cns of Sum core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ConsumerB.lean#L124-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ConsumerB.lean#L124-L148

import Definitions.hex_d3.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_ConsumerA
import Definitions.hex_57.hex_39.Def_Formalism_PeriodIntegrals_ZuckTensor
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_40.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_ConsumerB
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
open MeasureTheory

theorem ReciprocityTheory.ChartRestriction.DS.G2.cns_ofSum_core (dual : Bool) {ε : Fin n → Bool} {μ lam' : Fin n → ℝ}
    {T : S7.KType ε (lowK ε μ)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} (hok : cns_Ok ε μ T Ψ)
    {T' : S7.KType ε (lowK ε lam')} {Ψ' : Matrix (Fin n) (Fin n) ℂ → (T'.V →L[ℂ] T'.V)}
    (hok' : cns_Ok ε lam' T' Ψ') (s : Fin n) (hlam' : lam' = shiftF dual μ s) {x' z' : smD ε (rreg ε)}
    (hx' : x' ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ' T'.w))
    (hz' : z' ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ' T'.w)) :
    ∃ f F : Fin n → smD ε (rreg ε), f ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ T.w)) ∧
      F ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ T.w)) ∧
      ∀ g ∈ UJset ε, inner ℂ ((z' : smD ε (rreg ε)) : L2 ε) (rreg ε g ((x' : smD ε (rreg ε)) : L2 ε)) =
        ∑ c, inner ℂ ((f c : smD ε (rreg ε)) : L2 ε)
          (tensGrp dual (rreg ε) g (fun d => ((F d : smD ε (rreg ε)) : L2 ε)) c) := by sorry
