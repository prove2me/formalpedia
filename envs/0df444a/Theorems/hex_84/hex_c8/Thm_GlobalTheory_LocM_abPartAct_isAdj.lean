-- Prove2me | Theorems.hex_84.hex_c8.Thm_GlobalTheory_LocM_abPartAct_isAdj
-- name    : GlobalTheory.LocM.abPartAct_isAdj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T13:53:25.092766+00:00
-- url     : https://prove2.me/theorems/84c8dc14-9eb6-5411-bfe9-9432cfb0b2ca
-- title:
--   Loc M: ab Part Act is Adj
-- statement:
--   The Loc M construction uses the ab Part Act is Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbPartActIsAdj.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbPartActIsAdj.lean#L22-L52

import Mathlib
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RestrictionPoincareBundle
import Definitions.hex_63.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_TensPtsSt
import Definitions.hex_49.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RelAmpleOfAmpleOnClosedSubschemeLocalBase
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbPartActIsAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.Vert GlobalTheory.LocM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.LocM
open ReciprocityTheory.ChartRestriction.G.Out (RosatiAdj rosatiφ rosatiε)
open GlobalTheory.CechPic

theorem GlobalTheory.LocM.abPartAct_isAdj (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (I : Ideal R) (t : SAB H (Sp R)) (U : PELUnif I t) :
    GlobalTheory.HermTensor.IsAdj (abPartAct U) U.D.toPre.P.L := by sorry
