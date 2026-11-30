-- Prove2me | Theorems.hex_c2.hex_10.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_geC_of_norm
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_geC_of_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:00:08.866519+00:00
-- url     : https://prove2.me/theorems/c2109057-3922-5fcf-8961-ca83d87cfc09
-- title:
--   Pf: ea ge C of norm
-- statement:
--   The Pf construction uses the ea ge C of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean#L53-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean#L53-L69

import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}
attribute [instance] ea_NormExt.nf ea_NormExt.um ea_NormExt.a0 ea_NormExt.ac ea_NormExt.tw

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_geC_of_norm (Y : Pend X) (E : ea_NormExt Y) {x : Y.Kc} {g : ℝ}
    (h : ‖algebraMap Y.Kc E.K' x‖ ≤ (p : ℝ) ^ (-g)) : Y.geC x g := by sorry
