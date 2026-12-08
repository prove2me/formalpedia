-- Prove2me | Theorems.hex_85.hex_84.Thm_GlobalTheory_TorRef_freeSt_of
-- name    : GlobalTheory.TorRef.freeSt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:10:46.852006+00:00
-- url     : https://prove2.me/theorems/858455f7-1d72-5b9f-b739-40b0b616a9b8
-- title:
--   Tor Ref: free St of
-- statement:
--   The Tor Ref construction uses the free St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HomExtNormalSt.lean#L505-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HomExtNormalSt.lean#L505-L510

import Mathlib
import Definitions.hex_0c.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostRootComplexEqPmSqrt
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_73.hex_0e.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LogResStC
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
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
open MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam
open scoped CategoryTheory.Obj Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.freeSt_of (h₁ : FreeClosedSt) (h₂ : IndepSpreadSt) (h₃ : FreeTraitSt) : FreeSt := by sorry
