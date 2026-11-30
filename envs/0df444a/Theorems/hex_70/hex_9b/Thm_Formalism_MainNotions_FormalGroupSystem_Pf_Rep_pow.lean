-- Prove2me | Theorems.hex_70.hex_9b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_pow
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Rep.pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:59:59.802334+00:00
-- url     : https://prove2.me/theorems/709bca44-974b-45bd-9d40-482720b9f85d
-- title:
--   Rep: pow
-- statement:
--   The Rep construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L144-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L144-L152

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Rep.pow (hfr : IsFractionRing X.G.O X.G.Kf) {x : X.G.Kf} {N : ℤ} (hx : Rep X x N) (k : ℕ) :
    Rep X (x ^ k) (k * N) := by sorry
