-- Prove2me | Theorems.hex_6c.hex_93.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_asai_of
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.asai_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:19:20.036402+00:00
-- url     : https://prove2.me/theorems/6c938ec9-3656-58e2-b816-f191a61ec9a5
-- title:
--   Rank Two Descent: asai of
-- statement:
--   The Rank Two Descent construction uses the asai of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/ExistsBad.lean#L51-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/ExistsBad.lean#L51-L90

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Mathlib
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_aa.hex_e6.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_RealStructures_Imports
import Definitions.hex_8b.hex_62.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_ImportsBis
import Definitions.hex_81.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_HeckeCharacterEqOfCofinite
import Definitions.hex_9f.hex_73.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_ExistsBad
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global
open UpperTheory.ConvolutionTheory.R2
open UpperTheory.ConvolutionTheory.RankTwoDescent

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.asai_of :
    TrAdm → ExGd → ChEx → AsEx → Ext → Lan → AsaiNV := by sorry
