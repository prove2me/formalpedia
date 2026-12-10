-- Prove2me | Theorems.hex_a9.hex_65.Thm_PositivityTheory_Rg_Rsw_Kplug_FormalGroupLawNegation_LocRep_cont
-- name    : PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation.LocRep.cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:12:17.579048+00:00
-- url     : https://prove2.me/theorems/a965308d-0897-5946-89a5-74ae24dc5c36
-- title:
--   Loc Rep: cont
-- statement:
--   The Loc Rep construction uses the cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/LocalRepresentationSmoothness.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/LocalRepresentationSmoothness.lean#L51-L55

import Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
import Definitions.hex_90.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_LocalRepresentationSmoothness
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Eis
open GlobalTheory.StdUnn PositivityTheory.Rg.Rsw
open Filter Topology Set Metric
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Kplug PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation
variable {D : D7} (V : HSp D) (Φ : ℂ → GA D (dblSp V) → ℂ) (d : Polynomial ℂ)
variable {V Φ d}

theorem PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation.LocRep.cont {z : ℂ} (h : LocRep V Φ d z) (g : GA D (dblSp V)) :
    ContinuousAt (fun y : ℂ × GA D (dblSp V) => Ek V Φ d y.1 y.2) (z, g) := by sorry
