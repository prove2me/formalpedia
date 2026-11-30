-- Prove2me | Theorems.hex_ce.hex_04.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_foldY_prod
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.foldY_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:55:27.652269+00:00
-- url     : https://prove2.me/theorems/ce04507e-fe4b-5981-824a-08824bd1b938
-- title:
--   Pf: fold Y prod
-- statement:
--   The Pf construction uses the fold Y prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L218-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L218-L220

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.foldY_prod (G : GAtP p) (m : ℕ) (l : List (Fin G.P.nV)) (x : G.Fn) :
    foldY G m l x = ((l.map fun v => yEnd G v ^ m).prod) x := by sorry
