-- Prove2me | Theorems.hex_a7.hex_4c.Thm_Formalism_L2_etaN_eq_etaJ_of_statement
-- name    : Formalism.L2.etaN_eq_etaJ_of_statement
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:26.47202+00:00
-- url     : https://prove2.me/theorems/a74cc9dd-67ca-58ef-af00-e793b990e667
-- title:
--   L2: eta N eq eta J of statement
-- statement:
--   The L2 construction uses the eta N eq eta J of statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverStdL.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverStdL.lean#L26-L30

import Definitions.hex_a0.hex_12.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverFP
import Definitions.hex_3c.hex_ef.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeStdStatement
import Definitions.hex_7a.hex_98.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.BasicNotions
open Formalism Formalism.L2

theorem Formalism.L2.etaN_eq_etaJ_of_statement {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M)
    (h : ReciprocityTheory.ChartRestriction.L3H.HeckeStdStatement) (HT : HeckeTied D M) (hex : SplitEx D) {j : ℕ}
    {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) :
    etaN T j w = D.what₂.etaJ j w := by sorry
