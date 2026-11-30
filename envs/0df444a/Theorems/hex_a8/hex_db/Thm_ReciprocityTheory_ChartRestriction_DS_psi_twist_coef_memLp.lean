-- Prove2me | Theorems.hex_a8.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_psi_twist_coef_memLp
-- name    : ReciprocityTheory.ChartRestriction.DS.psi_twist_coef_memLp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:03:16.905169+00:00
-- url     : https://prove2.me/theorems/a8dba0cb-bdd6-5600-923b-96d0897e7841
-- title:
--   DS: psi twist coef mem Lp
-- statement:
--   The DS construction uses the psi twist coef mem Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/CuspProjectionOrthogonality.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/CuspProjectionOrthogonality.lean#L26-L36

import Definitions.hex_83.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_PosSemidefWeightedInnerNonneg
import Definitions.hex_3f.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CuspProjectionOrthogonality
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
open scoped ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam lam' : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {T' : S7.KType ε (lowK ε lam')}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {Ψ' : Matrix (Fin n) (Fin n) ℂ → (T'.V →L[ℂ] T'.V)}

theorem ReciprocityTheory.ChartRestriction.DS.psi_twist_coef_memLp (dual : Bool) (hP : IsPsiFor ε lam T Ψ)
    (hWT : ∀ v w : T.V, MemLp (fun g : Formalism.REAL.UJ ε => ((Real.sqrt (S7.hs (Formalism.MainNotions.S.umat g)) : ℝ) : ℂ) *
      inner ℂ w (Ψ (Formalism.MainNotions.S.umat g) v)) 2 (Formalism.REAL.muG ε)) (ξ ζ : Fin n → T.V) :
    MemLp (fun g : Formalism.REAL.UJ ε => ob2PsiCoef dual Ψ ξ ζ (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε) := by sorry
