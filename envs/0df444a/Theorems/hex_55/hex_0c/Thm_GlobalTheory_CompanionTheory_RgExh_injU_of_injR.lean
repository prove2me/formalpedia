-- Prove2me | Theorems.hex_55.hex_0c.Thm_GlobalTheory_CompanionTheory_RgExh_injU_of_injR
-- name    : GlobalTheory.CompanionTheory.RgExh.injU_of_injR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:04:40.74858+00:00
-- url     : https://prove2.me/theorems/550cf0be-1518-5c59-b548-0e4545eed96a
-- title:
--   Rg Exh: inj U of inj R
-- statement:
--   The Rg Exh construction uses the inj U of inj R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InjUOfInjR.lean#L25-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InjUOfInjR.lean#L25-L80

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_ed.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BoundaryCreationAnticommutatorStatement
import Definitions.hex_56.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionUnitaryAdjointStatement
import Definitions.hex_66.hex_0c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimInvariantSubspaceAdjointPairStatement
import Definitions.hex_75.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LocallyFiniteLeviInvariantSubspaceStatement
import Definitions.hex_35.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightVectorKilledByRaisingStatement
import Definitions.hex_3c.hex_88.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLeviStatement
import Definitions.hex_2a.hex_43.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsOrderedCreationListStatement
import Definitions.hex_fe.hex_d3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CreationProductSingleBasisStatement
import Definitions.hex_b5.hex_bd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CreationProductSupportDegreeStatement
import Definitions.hex_9a.hex_aa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundaryStatement
import Definitions.hex_a6.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InjUOfInjR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExh

theorem GlobalTheory.CompanionTheory.RgExh.injU_of_injR : CompanionTheory.RgExh.U.InjR → CompanionTheory.RgExh.U.InjU := by sorry
