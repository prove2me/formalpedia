-- Prove2me | Theorems.hex_b6.hex_4b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_stRepro_integrable__60dfb63d5211
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_stRepro_integrable__60dfb63d5211
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:36:56.349863+00:00
-- url     : https://prove2.me/theorems/b64b2dc0-637d-56ce-b7d5-ccd01b1a1a0c
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 st Repro integrable  60dfb63d5211: P2 M Reciprocity Theory Chart Restriction DS Mult1 st Repro integrable  60dfb63d5211
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 st Repro integrable  60dfb63d5211 construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 st Repro integrable  60dfb63d5211 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepro.lean#L158-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepro.lean#L158-L168

import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Definitions.hex_e2.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSInt
import Definitions.hex_91.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReproducingFormula
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_stRepro_integrable__60dfb63d5211 (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D)
    (haM : aM k r ≤ X.a) {u v : X.Hs} (hu : u ∈ Vfl X) (hv : v ∈ Vfl X) :
    Integrable (fun y : Mt k r => ⟪v, X.σ (Matrix.of y) X.w⟫_ℂ • beOp D X u (X.σ (Matrix.of y) X.w)) D.μG := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«stRepro_integrable₂» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_stRepro_integrable__60dfb63d5211
