-- Prove2me | Theorems.hex_7c.hex_59.Thm_GlobalTheory_TorRef_cmpSt_of_sabExtNormalSt
-- name    : GlobalTheory.TorRef.cmpSt_of_sabExtNormalSt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:45:51.220951+00:00
-- url     : https://prove2.me/theorems/7c59da04-cae4-58cb-857a-1fee32500937
-- title:
--   Tor Ref: cmp St of sab Ext Normal St
-- statement:
--   The Tor Ref construction uses the cmp St of sab Ext Normal St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CmpStOfSabExtNormalSt.lean#L19-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CmpStOfSabExtNormalSt.lean#L19-L44

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmpStOfSabExtNormalSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.cmpSt_of_sabExtNormalSt : SabExtNormalSt → CmpSt := by sorry
