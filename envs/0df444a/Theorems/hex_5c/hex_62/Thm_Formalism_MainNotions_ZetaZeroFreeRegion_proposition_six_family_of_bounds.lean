-- Prove2me | Theorems.hex_5c.hex_62.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_proposition_six_family_of_bounds
-- name    : Formalism.MainNotions.ZetaZeroFreeRegion.proposition_six_family_of_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:11:28.12526+00:00
-- url     : https://prove2.me/theorems/5c621f7c-131a-5fc0-bb7d-52c091d49b40
-- title:
--   Zeta Zero Free Region: proposition six family of bounds
-- statement:
--   The Zeta Zero Free Region construction uses the proposition six family of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L46-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L46-L66

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.ZetaZeroFreeRegion.proposition_six_family_of_bounds (Fm : DFamP) (ε0 : ℝ)
    (h5 : ∀ ε h0 h1, ShortIntervalPrimes.FamilyPrimesAsPropTwoFive (Fm ε h0 h1)) (h6 : ∀ ε h0 h1, ShortIntervalPrimes.Conclusion6Family (Fm ε h0 h1)) :
    ZetaZeroFreeRegion.FamilyPropTwoSix Fm ε0 := by sorry
