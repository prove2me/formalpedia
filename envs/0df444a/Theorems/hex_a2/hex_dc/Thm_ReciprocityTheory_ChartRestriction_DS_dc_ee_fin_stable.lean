-- Prove2me | Theorems.hex_a2.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_dc_ee_fin_stable
-- name    : ReciprocityTheory.ChartRestriction.DS.dc_ee_fin_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:30:38.074114+00:00
-- url     : https://prove2.me/theorems/a2dc0b0e-7918-5957-b29b-870681c2a896
-- title:
--   DS: dc ee fin stable
-- statement:
--   The DS construction uses the dc ee fin stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompC.lean#L207-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompC.lean#L207-L272

import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
import Definitions.hex_d4.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwine
import Definitions.hex_5d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.dc_ee_fin_stable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D} {lam : Fin n → ℝ} (dual : Bool)
    (hE : IsGlRep E) (hU : IsInfUnitary ε E) (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v) (hgap : StdGap ε lam) :
    ∃ W : Submodule ℂ (Fin n → D), FiniteDimensional ℂ W ∧ tensSub V ≤ W ∧
      W ≤ tensSub (genSub E V) ∧ ∀ f ∈ W, eeF dual E f ∈ W := by sorry
