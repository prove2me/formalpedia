-- Prove2me | Theorems.hex_a7.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_G2_cns_pole
-- name    : ReciprocityTheory.ChartRestriction.DS.G2.cns_pole
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T17:20:29.147244+00:00
-- url     : https://prove2.me/theorems/a7e1b086-3943-54a4-8ccf-ef10c40b0841
-- title:
--   G2: cns pole
-- statement:
--   The G2 construction uses the cns pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ConsumerB.lean#L54-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ConsumerB.lean#L54-L76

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

theorem ReciprocityTheory.ChartRestriction.DS.G2.cns_pole (dual : Bool) {ε : Fin n → Bool} {μ : Fin n → ℝ} (hμ : S7.IsHCParam μ)
    {T : S7.KType ε (lowK ε μ)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
    (hgap : StdGap ε μ) (hP : IsPsiFor ε μ T Ψ) (hv₀ : v₀ ≠ 0)
    (hW : (∀ v ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀), ∀ w ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀),
        MemLp (fun g : Formalism.REAL.UJ ε => ((Real.sqrt (S7.hs (Formalism.MainNotions.S.umat g)) : ℝ) : ℂ) *
          inner ℂ ((w : smD ε (rreg ε)) : L2 ε) (rreg ε (Formalism.MainNotions.S.umat g) ((v : smD ε (rreg ε)) : L2 ε))) 2
          (Formalism.REAL.muG ε)))
    (hG : HasGelfandChar (smE ε (rreg ε)) μ (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)))
    {z : ℂ} {f : Fin n → smD ε (rreg ε)} (hf : f ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)))
    (hf0 : f ≠ 0) (he : eeF dual (smE ε (rreg ε)) f = z • f) :
    ∃ s, S7.IsHCParam (shiftF dual μ s) ∧ z = poleF dual μ s := by sorry
