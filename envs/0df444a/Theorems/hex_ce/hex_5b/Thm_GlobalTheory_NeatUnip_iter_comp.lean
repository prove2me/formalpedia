-- Prove2me | Theorems.hex_ce.hex_5b.Thm_GlobalTheory_NeatUnip_iter_comp
-- name    : GlobalTheory.NeatUnip.iter_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:58:41.961463+00:00
-- url     : https://prove2.me/theorems/ce5b0c9f-d74c-5793-80ed-d785f44c621e
-- title:
--   Neat Unip: iter comp
-- statement:
--   The Neat Unip construction uses the iter comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallTorsionSetForEndomorphism.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmallTorsionSetForEndomorphism.lean#L22-L29

import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_90.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionPointsDivisible
import Definitions.hex_eb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqIdStatement
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimaryTorsionDivisibleAndTorsionEqIdealTorsionStatement
import Definitions.hex_0b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfKillsIdealPowerTorsionSemiAbelianStatement
import Definitions.hex_1b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallTorsionSetForEndomorphism
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
open GlobalTheory GlobalTheory.NeatUnip

theorem GlobalTheory.NeatUnip.iter_comp {k : Type} [Field k] {G : Over (Sp k)} [GrpObj G] (α : G ⟶ G) (n : ℕ)
    (x : 𝟙_ (Over (Sp k)) ⟶ G) :
    x ≫ (fun f : G ⟶ G => f ≫ α)^[n] (𝟙 G) = (fun z => z ≫ α)^[n] x := by sorry
