-- Prove2me | Theorems.hex_a4.hex_e0.Thm_GlobalTheory_CenIntAtLoc_coeff_mapCoef
-- name    : GlobalTheory.CenIntAtLoc.coeff_mapCoef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:43:29.807233+00:00
-- url     : https://prove2.me/theorems/a4e0bf87-6ac2-5145-bb1f-e9d7be95ce62
-- title:
--   Cen Int At Loc: coeff map Coef
-- statement:
--   The Cen Int At Loc construction uses the coeff map Coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralCharacterIntegral.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralCharacterIntegral.lean#L44-L46

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_35.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsXdAllIff
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_4c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JumpsCardOfBuilt
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralGroupAlgebraOpPreservesIntegralLevelFormsStatement
import Definitions.hex_8e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LargeCoefficientFieldContainsTwistValues
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_16.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralCharacterIntegral
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open scoped Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.CenIntAtLoc
open Formalism.L2.DIV

theorem GlobalTheory.CenIntAtLoc.coeff_mapCoef {R S M : Type} [CommRing R] [CommRing S] (f : R →+* S) (z : MonoidAlgebra R M) (m : M) :
    (Formalism.MainNotions.PairedCharacterCondition.mapCoef f z).coeff m = f (z.coeff m) := by sorry
