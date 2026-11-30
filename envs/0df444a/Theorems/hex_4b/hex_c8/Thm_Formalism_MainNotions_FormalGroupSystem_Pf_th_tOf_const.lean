-- Prove2me | Theorems.hex_4b.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_tOf_const
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_tOf_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:04:40.114955+00:00
-- url     : https://prove2.me/theorems/4bc8dcfb-0b88-5b22-9c2a-8851e8c3f776
-- title:
--   Pf: th t Of const
-- statement:
--   The Pf construction uses the th t Of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean#L69-L74

import Definitions.hex_c6.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpRename
import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_tOf_const {K' σ τ : Type} [Field K'] (vp : K') (μ : PowerSeries K') (h0 : PowerSeries.constantCoeff μ = 0)
    (L : σ → MvPowerSeries τ K') (hL0 : ∀ i, MvPowerSeries.constantCoeff (L i) = 0) (i : σ) :
    MvPowerSeries.constantCoeff (tOf vp μ L i) = 0 := by sorry
