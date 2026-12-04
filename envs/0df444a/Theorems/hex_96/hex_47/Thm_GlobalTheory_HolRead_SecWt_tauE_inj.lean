-- Prove2me | Theorems.hex_96.hex_47.Thm_GlobalTheory_HolRead_SecWt_tauE_inj
-- name    : GlobalTheory.HolRead.SecWt.tauE_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:16:29.468912+00:00
-- url     : https://prove2.me/theorems/9647d535-c03c-5ea9-99b1-4abdfbd9c07b
-- title:
--   Sec Wt: tau E inj
-- statement:
--   The Sec Wt construction uses the tau E inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLabelAtUnfolding.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLabelAtUnfolding.lean#L42-L43

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Definitions.hex_ec.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLabelAtUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.SecWt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (conjEmb Coeff Level)

theorem GlobalTheory.HolRead.SecWt.tauE_inj (D : D7) : Function.Injective (tauE D) := by sorry
