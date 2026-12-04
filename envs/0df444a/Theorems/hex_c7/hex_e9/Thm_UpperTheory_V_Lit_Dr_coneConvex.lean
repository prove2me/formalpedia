-- Prove2me | Theorems.hex_c7.hex_e9.Thm_UpperTheory_V_Lit_Dr_coneConvex
-- name    : UpperTheory.V.Lit.Dr.coneConvex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:50:30.183944+00:00
-- url     : https://prove2.me/theorems/c7e9a740-fe07-515b-b689-c0da96e5e85b
-- title:
--   Dr: cone Convex
-- statement:
--   The Dr construction uses the cone Convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/ConeConvex.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/ConeConvex.lean#L10-L31

import Definitions.hex_ad.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ConePos
import Definitions.hex_23.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_ConeConvex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct ContDiff ComplexOrder
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr

theorem UpperTheory.V.Lit.Dr.coneConvex : ConeConvex := by sorry
