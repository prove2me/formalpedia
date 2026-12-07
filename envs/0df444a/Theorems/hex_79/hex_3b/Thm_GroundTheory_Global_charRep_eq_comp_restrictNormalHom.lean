-- Prove2me | Theorems.hex_79.hex_3b.Thm_GroundTheory_Global_charRep_eq_comp_restrictNormalHom
-- name    : GroundTheory.Global.charRep_eq_comp_restrictNormalHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:45.931814+00:00
-- url     : https://prove2.me/theorems/793b7de5-371f-57fe-8f48-c9bd72e43b39
-- title:
--   Global: char Rep eq comp restrict Normal Hom
-- statement:
--   The Global construction uses the char Rep eq comp restrict Normal Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorOneDim.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorOneDim.lean#L87-L90

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_bc.hex_25.Def_GroundTheory_LocalFields_ArtinConductorMax
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Theorems.hex_7d.hex_28.Thm_GroundTheory_Global_IsArithFrobAt_restrictNormalHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)

theorem GroundTheory.Global.charRep_eq_comp_restrictNormalHom :
    charRep χ = (charRep (charBar χ)).comp (AlgEquiv.restrictNormalHom (charField χ)) := by sorry
