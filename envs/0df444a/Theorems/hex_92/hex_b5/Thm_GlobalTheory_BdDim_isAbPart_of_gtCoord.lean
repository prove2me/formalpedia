-- Prove2me | Theorems.hex_92.hex_b5.Thm_GlobalTheory_BdDim_isAbPart_of_gtCoord
-- name    : GlobalTheory.BdDim.isAbPart_of_gtCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:56:45.388232+00:00
-- url     : https://prove2.me/theorems/92b55244-19e7-5104-ab12-5ae233435606
-- title:
--   Bd Dim: is Ab Part of gt Coord
-- statement:
--   The Bd Dim construction uses the is Ab Part of gt Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPelReductionLieMultiplicity.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPelReductionLieMultiplicity.lean#L23-L41

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbPartActIsAdj
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_c4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroup
import Definitions.hex_b1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumOfTorusCoords
import Definitions.hex_ba.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumBaseChangeMaps
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfProperGenericTorusExtensionSpecialFiber
import Definitions.hex_96.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPatOfPolAV
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_5a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPelReductionLieMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.BdDim

theorem GlobalTheory.BdDim.isAbPart_of_gtCoord {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (D : Out.DegPre R) (e : ℕ)
    (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (g : Out.GtCoord I D e G) {k : Type} [Field k] (r : R →+* k)
    (hr : ∀ a ∈ I ^ (e + 1), r a = 0) : IsAbPart G (spMap r) D.P.A (spMap r) := by sorry
