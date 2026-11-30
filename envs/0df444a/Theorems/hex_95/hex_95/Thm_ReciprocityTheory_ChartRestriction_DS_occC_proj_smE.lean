-- Prove2me | Theorems.hex_95.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_occC_proj_smE
-- name    : ReciprocityTheory.ChartRestriction.DS.occC_proj_smE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:46:23.550877+00:00
-- url     : https://prove2.me/theorems/95959c57-89a1-539b-ac77-be82a882a80a
-- title:
--   DS: occ C proj sm E
-- statement:
--   The DS construction uses the occ C proj sm E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/OccCExistsPs.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/OccCExistsPs.lean#L46-L51

import Definitions.hex_fa.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccATensWordMem
import Definitions.hex_59.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccBLowKShiftF
import Definitions.hex_8d.hex_8f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccurrencePhiSmoothL2
import Definitions.hex_61.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccCExistsPs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam lam' : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {T' : S7.KType ε (lowK ε lam')}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {Ψ' : Matrix (Fin n) (Fin n) ℂ → (T'.V →L[ℂ] T'.V)}
  {v₀ : T.V} {v₀' : T'.V}

theorem ReciprocityTheory.ChartRestriction.DS.occC_proj_smE (hgap' : StdGap ε lam') (hP' : IsPsiFor ε lam' T' Ψ') (hv₀' : v₀' ≠ 0) (x : smD ε (rreg ε))
    (a b : Fin n) :
    ((smE ε (rreg ε) a b ⟨((Hlam ε Ψ' v₀').orthogonalProjectionOnto (x : L2 ε) : L2 ε),
        occC_proj_smD hgap' hP' hv₀' x x.2⟩ : smD ε (rreg ε)) : L2 ε) =
      ((Hlam ε Ψ' v₀').orthogonalProjectionOnto ((smE ε (rreg ε) a b x : smD ε (rreg ε)) : L2 ε) : L2 ε) := by sorry
