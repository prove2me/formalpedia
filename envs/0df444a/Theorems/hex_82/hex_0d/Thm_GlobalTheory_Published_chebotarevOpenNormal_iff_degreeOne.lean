-- Prove2me | Theorems.hex_82.hex_0d.Thm_GlobalTheory_Published_chebotarevOpenNormal_iff_degreeOne
-- name    : GlobalTheory.Published.chebotarevOpenNormal_iff_degreeOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:57.53603+00:00
-- url     : https://prove2.me/theorems/820da68c-d3b5-4422-bfb7-f9b8284294cf
-- title:
--   Published: chebotarev Open Normal iff degree One
-- statement:
--   The Published construction uses the chebotarev Open Normal iff degree One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ChebotarevOpenNormalIffDegreeOne.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ChebotarevOpenNormalIffDegreeOne.lean#L21-L22

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_73.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevOpenNormalIffDegreeOne_e5bb70bc307b329d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.chebotarevOpenNormal_iff_degreeOne : ChebotarevOpenNormal ↔ ChebotarevDegreeOne := by sorry
