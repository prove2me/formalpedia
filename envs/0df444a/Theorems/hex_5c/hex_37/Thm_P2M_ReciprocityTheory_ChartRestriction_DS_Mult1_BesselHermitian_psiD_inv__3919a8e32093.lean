-- Prove2me | Theorems.hex_5c.hex_37.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_psiD_inv__3919a8e32093
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_psiD_inv__3919a8e32093
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:45:35.243288+00:00
-- url     : https://prove2.me/theorems/5c37b692-572f-4c9a-8fe3-6a9d4f33b22b
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 Bessel Hermitian psi D inv  3919a8e32093: P2 M Reciprocity Theory Chart Restriction DS Mult1 Bessel Hermitian psi D inv  3919a8e32093
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 Bessel Hermitian psi D inv  3919a8e32093 construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 Bessel Hermitian psi D inv  3919a8e32093 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeHerm.lean#L143-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeHerm.lean#L143-L160

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ab.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselHermitian
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
  (D : RealPlaceData k r Wp Wp) (X : SigData k r)

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_psiD_inv__3919a8e32093 (hEA : EllAdd) (hCN : ClosedN) {m : Mat k r} (hm : m ∈ Nset k r) :
    psiD D m⁻¹ = star (psiD D m) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«BesselHermitian».«psiD_inv'» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselHermitian_psiD_inv__3919a8e32093
