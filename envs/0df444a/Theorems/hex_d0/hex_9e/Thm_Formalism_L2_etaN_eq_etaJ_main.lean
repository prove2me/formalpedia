-- Prove2me | Theorems.hex_d0.hex_9e.Thm_Formalism_L2_etaN_eq_etaJ_main
-- name    : Formalism.L2.etaN_eq_etaJ_main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:27.814301+00:00
-- url     : https://prove2.me/theorems/d09e1b5c-c453-56b5-836c-ece2915880b7
-- title:
--   L2: eta N eq eta J main
-- statement:
--   The L2 construction uses the eta N eq eta J main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverMain.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverMain.lean#L23-L27

import Definitions.hex_7a.hex_98.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdL
import Definitions.hex_fa.hex_eb.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverSplit
import Definitions.hex_d6.hex_6b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverMain
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open Formalism Formalism.L2

theorem Formalism.L2.etaN_eq_etaJ_main {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M) (h : ReciprocityTheory.ChartRestriction.L3H.HeckeStdStatement)
    (HT : HeckeTied D M) (hstar : ∀ z : D.host.E, D.host.conj z = IsCMField.complexConj _ z) {j : ℕ}
    {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) :
    etaN T j w = D.what₂.etaJ j w := by sorry
