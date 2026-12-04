-- Prove2me | Theorems.hex_cd.hex_f2.Thm_GlobalTheory_HolRead_SecWt_relab_inj
-- name    : GlobalTheory.HolRead.SecWt.relab_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:53:41.899077+00:00
-- url     : https://prove2.me/theorems/cdf2b5c7-ae47-5675-9a3c-3d042a3ed0ae
-- title:
--   Sec Wt: relab inj
-- statement:
--   The Sec Wt construction uses the relab inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLabelAtUnfolding.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLabelAtUnfolding.lean#L18-L21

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {l : Level H}

theorem GlobalTheory.HolRead.SecWt.relab_inj (c : Coeff l) (σ : c.F →+* ℂ) : Function.Injective (relab (E := E) c σ) := by sorry
