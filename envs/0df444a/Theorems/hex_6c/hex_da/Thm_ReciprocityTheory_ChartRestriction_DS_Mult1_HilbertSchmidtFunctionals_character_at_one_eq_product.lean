-- Prove2me | Theorems.hex_6c.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HilbertSchmidtFunctionals_character_at_one_eq_product
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals.character_at_one_eq_product
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:45:01.660906+00:00
-- url     : https://prove2.me/theorems/6cdae251-4871-53eb-b82e-3af36452de1c
-- title:
--   Hilbert Schmidt Functionals: character at one eq product
-- statement:
--   The Hilbert Schmidt Functionals construction uses the character at one eq product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HilbertSchmidtContinuousFunctional.lean#L142-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HilbertSchmidtContinuousFunctional.lean#L142-L149

import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_37.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HilbertSchmidtContinuousFunctional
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.HilbertSchmidtFunctionals.character_at_one_eq_product (D : RealPlaceData k r Wp Wp) (hz : D.z' = D.z) (p : SS k r) :
    xiTau D (1, 1) p = psiD D (Matrix.of p.1.2) * star (psiD D (Matrix.of p.2.2)) := by sorry
