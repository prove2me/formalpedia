-- Prove2me | Theorems.hex_c3.hex_d9.Thm_GlobalTheory_LimitTop_closedAtL
-- name    : GlobalTheory.LimitTop.closedAtL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:33.685693+00:00
-- url     : https://prove2.me/theorems/c3d9b3f7-8445-5442-bd28-87e7bacba13e
-- title:
--   Limit Top: closed At L
-- statement:
--   The Limit Top construction uses the closed At L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClosedAtL.lean#L25-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClosedAtL.lean#L25-L117

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_48.hex_7c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HasLevel
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamGaloisSideIffDeRhamAtLocalEmbedding
import Definitions.hex_ab.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedOfCover
import Definitions.hex_e3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverExists
import Definitions.hex_ee.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverPull
import Definitions.hex_b8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSstOfCoordRev
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClosedAtL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong
noncomputable section
open GlobalTheory GlobalTheory.LimitTop
open Matrix Formalism.WeaklyAdmissibleFiltrations

theorem GlobalTheory.LimitTop.closedAtL : ClosedAtL := by sorry
