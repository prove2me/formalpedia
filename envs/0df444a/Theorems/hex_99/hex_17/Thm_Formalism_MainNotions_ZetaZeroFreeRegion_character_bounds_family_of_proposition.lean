-- Prove2me | Theorems.hex_99.hex_17.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_character_bounds_family_of_proposition
-- name    : Formalism.MainNotions.ZetaZeroFreeRegion.character_bounds_family_of_proposition
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:10:23.91428+00:00
-- url     : https://prove2.me/theorems/99178df5-e0b6-5048-abe1-8338459214e8
-- title:
--   Zeta Zero Free Region: character bounds family of proposition
-- statement:
--   The Zeta Zero Free Region construction uses the character bounds family of proposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L68-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L68-L80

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

theorem Formalism.MainNotions.ZetaZeroFreeRegion.character_bounds_family_of_proposition (Fm : DFamP) (ε0 : ℝ)
    (h5 : ∀ ε h0 h1, ShortIntervalPrimes.FamilyPrimesAsPropTwoFive (Fm ε h0 h1)) : ZetaZeroFreeRegion.FamilyCharacterSumBounds Fm ε0 := by sorry
