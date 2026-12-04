-- Prove2me | Theorems.hex_c7.hex_d1.Thm_P2M_GlobalTheory_TorLie_one_left__28a1a7c01fd5
-- name    : P2M_GlobalTheory_TorLie_one_left__28a1a7c01fd5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:06:36.269474+00:00
-- url     : https://prove2.me/theorems/c7d190ec-b68d-58c7-8051-8e921b947e3a
-- title:
--   P2 M Global Theory Tor Lie one left  28a1a7c01fd5: P2 M Global Theory Tor Lie one left  28a1a7c01fd5
-- statement:
--   The P2 M Global Theory Tor Lie one left  28a1a7c01fd5 construction uses the P2 M Global Theory Tor Lie one left  28a1a7c01fd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricPartFibreLieAlgebraCharacters.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricPartFibreLieAlgebraCharacters.lean#L25-L27

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_2e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionPullbackCartesianGroupSchemesStatement
import Definitions.hex_64.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomCharacterEndOfTorusExtensionActionStatement
import Definitions.hex_ab.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusTangentVectorsAddMonoidHomStatement
import Definitions.hex_bd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricPartFibreLieAlgebraCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorLie
variable {S Z : Scheme.{0}} {G : Over S} [GrpObj G]

theorem P2M_GlobalTheory_TorLie_one_left__28a1a7c01fd5 (T : Over S) : (1 : T ⟶ G).left = T.hom ≫ η[G].left := by sorry

alias «GlobalTheory».«TorLie».«one_left'» := P2M_GlobalTheory_TorLie_one_left__28a1a7c01fd5
