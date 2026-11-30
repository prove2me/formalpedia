-- Prove2me | Theorems.hex_56.hex_03.Thm_Formalism_L2_etaN_eq_etaJ_of_plain
-- name    : Formalism.L2.etaN_eq_etaJ_of_plain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:28.345713+00:00
-- url     : https://prove2.me/theorems/56032f33-9d79-5dc5-9434-2b3f81b6acd0
-- title:
--   L2: eta N eq eta J of plain
-- statement:
--   The L2 construction uses the eta N eq eta J of plain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverFP.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverFP.lean#L27-L30

import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
import Definitions.hex_3e.hex_75.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverF
import Definitions.hex_a0.hex_12.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverFP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.L2

theorem Formalism.L2.etaN_eq_etaJ_of_plain {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M) (hP : HeckeStdPlain) (HT : HeckeTied D M)
    (hex : SplitEx D) {j : ℕ} {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (hw : D.what₂.muAt w ≠ D.what₂.mu0) : etaN T j w = D.what₂.etaJ j w := by sorry
