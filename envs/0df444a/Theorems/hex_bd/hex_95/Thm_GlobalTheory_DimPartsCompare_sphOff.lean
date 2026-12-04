-- Prove2me | Theorems.hex_bd.hex_95.Thm_GlobalTheory_DimPartsCompare_sphOff
-- name    : GlobalTheory.DimPartsCompare.sphOff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:35:39.539486+00:00
-- url     : https://prove2.me/theorems/bd95d146-6519-59eb-a98c-ec376529f7ec
-- title:
--   Dim Parts Compare: sph Off
-- statement:
--   The Dim Parts Compare construction uses the sph Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimPartsAtIffBadAndOff.lean#L269-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimPartsAtIffBadAndOff.lean#L269-L299

import Mathlib
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_df.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToPartFrob
import Definitions.hex_6b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsSemisimpleParameterGLFiniteFieldStatement
import Definitions.hex_46.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeMonicPolyLabelsSemisimpleParameterStatement
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameLabelsOfGenerator
import Definitions.hex_91.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicCharacterEqProdSuperdiagonalSum
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicShapeIntegralWeightGoodEmbedding
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_5a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaLSeriesWeightsOfGreenCuspidalParametrisatio
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TameGeneratorWindow
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf LevelP P0)
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SumWCompare
open scoped TensorProduct
open GlobalTheory GlobalTheory.DimPartsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}

theorem GlobalTheory.DimPartsCompare.sphOff {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} (hβ : BadPlacesGoodCoefficients.IsFrameAtG V β) (hr : V.rank = D.R.r)
    {Pg : Finset (Pl D.host.E)} (h : ∀ PP ∈ Pg, ∃ k, ((D.host.g k : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal)
    (P : LevelP Pg D.R.r ℂ) (fr : Lev.Frm) :
    SphOff (Lev.levG V β (LinearCoefficientData.datR V hr Pg P fr) : Set (GA D V)) (Lev.levChi V β (LinearCoefficientData.datR V hr Pg P fr))
      (BadPlacesGoodCoefficients.badPlaces D) := by sorry
