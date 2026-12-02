-- Prove2me | Theorems.hex_d0.hex_4b.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_ramified_values_family_holds
-- name    : Formalism.MainNotions.ZetaZeroFreeRegion.ramified_values_family_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:11:33.457734+00:00
-- url     : https://prove2.me/theorems/d04bcd16-c3ec-5b19-b06c-be27bea47f16
-- title:
--   Zeta Zero Free Region: ramified values family holds
-- statement:
--   The Zeta Zero Free Region construction uses the ramified values family holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L86-L88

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

theorem Formalism.MainNotions.ZetaZeroFreeRegion.ramified_values_family_holds (Fm : DFamP) (ε0 : ℝ) : ZetaZeroFreeRegion.FamilyRamifiedPrimeValues Fm ε0 := by sorry
