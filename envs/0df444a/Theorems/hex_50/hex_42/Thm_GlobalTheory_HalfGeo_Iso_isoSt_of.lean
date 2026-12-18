-- Prove2me | Theorems.hex_50.hex_42.Thm_GlobalTheory_HalfGeo_Iso_isoSt_of
-- name    : GlobalTheory.HalfGeo.Iso.isoSt_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:26:51.784178+00:00
-- url     : https://prove2.me/theorems/5042a5c6-b7e9-51af-911d-a64333c900f7
-- title:
--   Iso: iso St of
-- statement:
--   The Iso construction uses the iso St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyResultOfHodgeTateKernel.lean#L137-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyResultOfHodgeTateKernel.lean#L137-L200

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_76.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToOverSurjective
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_41.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivStdSymp
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_87.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateFreeOfCard
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_dd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyResultOfHodgeTateKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory.HTLat GlobalTheory.ChTor
open GlobalTheory GlobalTheory.HalfGeo GlobalTheory.HalfGeo.Iso
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.HalfGeo.Iso.isoSt_of : IntSt → LinSt → GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.HodgeTateKernelAtPoint → IsoSt := by sorry
