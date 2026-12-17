-- Prove2me | Theorems.hex_a0.hex_33.Thm_CompanionTheory_PfDual_trivLocus_pf
-- name    : CompanionTheory.PfDual.trivLocus_pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:59:02.489323+00:00
-- url     : https://prove2.me/theorems/a0339258-3858-5c47-a00d-a5dbb7b9a21b
-- title:
--   Pf Dual: triv Locus pf
-- statement:
--   The Pf Dual construction uses the triv Locus pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/DualAbelianSchemes/TrivLocus.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/DualAbelianSchemes/TrivLocus.lean#L18-L35

import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SurjectiveAppTopPullbackSndOfApp
import Definitions.hex_03.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppTopSurjective
import Definitions.hex_e7.hex_26.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_DualAbelianSchemes_TrivLocusB
import Definitions.hex_dc.hex_fd.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_DualAbelianSchemes_TrivLocus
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual
attribute [local instance] Over.cartesianMonoidalCategory
open CompanionTheory CompanionTheory.PfDual

theorem CompanionTheory.PfDual.trivLocus_pf : CompanionTheory.ObstructionTrivialLocus.TrivLocus := by sorry
