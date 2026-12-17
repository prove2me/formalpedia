-- Prove2me | Theorems.hex_db.hex_46.Thm_GlobalTheory_TorRef_blowExSt
-- name    : GlobalTheory.TorRef.blowExSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:48:03.152626+00:00
-- url     : https://prove2.me/theorems/db468cc0-d001-56f0-aee1-8ab1114c7ee5
-- title:
--   Tor Ref: blow Ex St
-- statement:
--   The Tor Ref construction uses the blow Ex St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupExistsHolds.lean#L22-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupExistsHolds.lean#L22-L98

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_ac.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryIdealPowerMapsStatement
import Definitions.hex_8b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPreimageEqRangeStatement
import Definitions.hex_5d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseImageBoundaryPowerStatement
import Definitions.hex_ef.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCartierOnNormalizedBlowupStatement
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalizedBlowupPolarizationStatement
import Definitions.hex_ec.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleTwistBlowupEventuallyStatement
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteNormalizationIsoStatement
import Definitions.hex_c0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.blowExSt : BlowExSt := by sorry
