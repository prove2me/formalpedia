-- Prove2me | Theorems.hex_c6.hex_3e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_beFam_eq
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.beFam_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:32:21.208045+00:00
-- url     : https://prove2.me/theorems/c63e286c-8947-420b-8c4a-3f19365707c2
-- title:
--   Pf: be Fam eq
-- statement:
--   The Pf construction uses the be Fam eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L122-L128

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.beFam_eq (v : X.Pl) (x : Fin (X.t + 1)) :
    Formalism.InvariantFactorPaths.G7.beFam ((p : X.G.Kf) ^ (X.G.P.n' v / 2)) (X.t + 1) x = X.qh v x.val := by sorry
