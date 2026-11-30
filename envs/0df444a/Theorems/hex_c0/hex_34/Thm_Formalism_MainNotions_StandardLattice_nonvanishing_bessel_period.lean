-- Prove2me | Theorems.hex_c0.hex_34.Thm_Formalism_MainNotions_StandardLattice_nonvanishing_bessel_period
-- name    : Formalism.MainNotions.StandardLattice.nonvanishing_bessel_period
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:48:11.819232+00:00
-- url     : https://prove2.me/theorems/c0347d9f-9d99-5682-95ba-9cb760654545
-- title:
--   Standard Lattice: nonvanishing bessel period
-- statement:
--   The Standard Lattice construction uses the nonvanishing bessel period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/NonvanishingBesselPeriod.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/NonvanishingBesselPeriod.lean#L6-L7

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_93.hex_39.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_NonvanishingBesselPeriod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice

theorem Formalism.MainNotions.StandardLattice.nonvanishing_bessel_period (D : Formalism.BasicNotions.D7) : NonvanishingBesselPeriod D := by sorry
