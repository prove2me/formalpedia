-- Prove2me | Theorems.hex_8d.hex_73.Thm_P2M_GlobalTheory_TowerWeil_unitOn_one__a9e3e5ed56d9
-- name    : P2M_GlobalTheory_TowerWeil_unitOn_one__a9e3e5ed56d9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:39.688578+00:00
-- url     : https://prove2.me/theorems/8d738b96-d042-5ed3-8271-6e30bdd9b675
-- title:
--   P2 M Global Theory Tower Weil unit On one  a9e3e5ed56d9: P2 M Global Theory Tower Weil unit On one  a9e3e5ed56d9
-- statement:
--   The P2 M Global Theory Tower Weil unit On one  a9e3e5ed56d9 construction uses the P2 M Global Theory Tower Weil unit On one  a9e3e5ed56d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfPowEqOne.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfPowEqOne.lean#L105-L106

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_62.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilIsDiagRoot
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegelTor
noncomputable section
open GlobalTheory GlobalTheory.TowerWeil
open GlobalTheory.CechPic GlobalTheory.DiagPairing

theorem P2M_GlobalTheory_TowerWeil_unitOn_one__a9e3e5ed56d9 {R : Type} [CommRing R] : unitOn (1 : Rˣ) = 1 := by sorry

alias «GlobalTheory».«TowerWeil».«unitOn_one'» := P2M_GlobalTheory_TowerWeil_unitOn_one__a9e3e5ed56d9
