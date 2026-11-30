-- Prove2me | Theorems.hex_a2.hex_93.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_coordZA_const
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.coordZA_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:15:46.013644+00:00
-- url     : https://prove2.me/theorems/a2939c57-09ae-588b-a5eb-87b22fbbfcc5
-- title:
--   Pf: coord ZA const
-- statement:
--   The Pf construction uses the coord ZA const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AllPlacesOfRestrictions.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/AllPlacesOfRestrictions.lean#L28-L31

import Definitions.hex_06.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelExpansionOfRestrictions
import Definitions.hex_a3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AllPlacesOfRestrictions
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
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.coordZA_const (K' : Type) [Field K'] [Algebra (K0 p) K'] (j : ℕ) (x : X.EA j ⊕ X.EA j) :
    MvPowerSeries.constantCoeff (X.coordZA K' j x) = 0 := by sorry
