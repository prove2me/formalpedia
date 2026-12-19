-- Prove2me | Theorems.hex_9e.hex_be.Thm_P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_L4_reAt_eq__dc464e443c36
-- name    : P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_L4_reAt_eq__dc464e443c36
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:04:40.393639+00:00
-- url     : https://prove2.me/theorems/9ebed677-5cb7-5984-ab0e-4d741e40cca6
-- title:
--   P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein L4 re At eq  dc464e443c36: P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein L4 re At eq  dc464e
-- statement:
--   The P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein L4 re At eq  dc464e443c36 construction uses the P2 M Upper Theory Hilbert Eisenstein Weight One Fourier Expansion Eisenstein L4 re At eq  dc464e443c36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LocalExpansionHolds.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LocalExpansionHolds.lean#L72-L74

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_a2.hex_62.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_UnitaryTransvectionZeroSecondMemClosure
import Definitions.hex_72.hex_75.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HcToIdele
import Definitions.hex_18.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchimedeanIntegralHolds
import Definitions.hex_f5.hex_8c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CoefficientDivisorHolds
import Definitions.hex_f6.hex_fb.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_QuasiCharConductorLoc
import Definitions.hex_04.hex_d1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_InverseSubstitutionHolds
import Definitions.hex_cf.hex_ec.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LocalIntegralOfSubstitution
import Definitions.hex_0b.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CharacterProductHolds
import Definitions.hex_44.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CharacterPositiveHolds
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
import Definitions.hex_d7.hex_22.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LocalExpansionHolds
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
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published GroundTheory.LocalField
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
open GroundTheory.Automorphic.GodementSection

theorem P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_L4_reAt_eq__dc464e443c36 (v : InfinitePlace F) (x : F) :
    reAt v x = InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v) x := by sorry

alias «UpperTheory».«HilbertEisensteinWeightOne».«FourierExpansionEisenstein».«L4».«reAt_eq'» := P2M_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_L4_reAt_eq__dc464e443c36
