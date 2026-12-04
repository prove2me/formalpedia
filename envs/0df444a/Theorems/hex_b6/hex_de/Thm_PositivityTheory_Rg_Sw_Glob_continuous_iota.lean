-- Prove2me | Theorems.hex_b6.hex_de.Thm_PositivityTheory_Rg_Sw_Glob_continuous_iota
-- name    : PositivityTheory.Rg.Sw.Glob.continuous_iota
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:49:04.234895+00:00
-- url     : https://prove2.me/theorems/b6dec025-de8a-5e61-a2e5-4a0aa95ee43b
-- title:
--   Glob: continuous iota
-- statement:
--   The Glob construction uses the continuous iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReidxConjTranspose.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReidxConjTranspose.lean#L71-L77

import Definitions.hex_e7.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousAtMN
import Definitions.hex_b4.hex_ff.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ReidxConjTranspose
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC
import Theorems.hex_c2.hex_be.Thm_GlobalTheory_FockCompare_Chart_continuous_iota

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open EmbP
open Formalism.IndefR.Eqv (psiT thetaC eq_thetaC)
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.continuous_iota (τ : D.what₂.Tau) : Continuous (iota (D := D) (n := n) τ) := by sorry
