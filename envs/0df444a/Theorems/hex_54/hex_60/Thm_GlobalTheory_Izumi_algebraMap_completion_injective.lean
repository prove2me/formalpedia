-- Prove2me | Theorems.hex_54.hex_60.Thm_GlobalTheory_Izumi_algebraMap_completion_injective
-- name    : GlobalTheory.Izumi.algebraMap_completion_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:25:30.506557+00:00
-- url     : https://prove2.me/theorems/54603652-06db-56ef-a124-052765c7066c
-- title:
--   Izumi: algebra Map completion injective
-- statement:
--   The Izumi construction uses the algebra Map completion injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IInfIzumiSmallValueIdealMapLeSpan.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IInfIzumiSmallValueIdealMapLeSpan.lean#L17-L21

import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionIsDomainAndIsIntegrallyClosed
import Definitions.hex_d8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroClassicalPointOfLocalHomAvoidingStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominatingLocalDomainEqMulMaximalStatement
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomPadicAlgClNeZeroStatement
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingEssFiniteTypeIntStatement
import Definitions.hex_db.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingResidueFieldFiniteOfClosedPointStatement
import Definitions.hex_1f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IInfIzumiSmallValueIdealMapLeSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor
open GlobalTheory.Izumi
noncomputable section
open GlobalTheory GlobalTheory.Izumi

theorem GlobalTheory.Izumi.algebraMap_completion_injective : ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A], Function.Injective (algebraMap A (AdicCompletion (maximalIdeal A) A)) := by sorry
