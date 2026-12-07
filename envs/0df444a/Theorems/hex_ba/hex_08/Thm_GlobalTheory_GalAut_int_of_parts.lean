-- Prove2me | Theorems.hex_ba.hex_08.Thm_GlobalTheory_GalAut_int_of_parts
-- name    : GlobalTheory.GalAut.int_of_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:12:17.599132+00:00
-- url     : https://prove2.me/theorems/ba0856ae-8612-5319-b5d2-5f459fa65c7a
-- title:
--   Gal Aut: int of parts
-- statement:
--   The Gal Aut construction uses the int of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmGaloisRepresentationOfHyp.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmGaloisRepresentationOfHyp.lean#L82-L87

import Mathlib
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasString
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockIsTheRun
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_84.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationCrystallineStatement
import Definitions.hex_f4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSphericalOfIsCompAlongSplit
import Definitions.hex_23.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfIsCompAlongSplit
import Definitions.hex_38.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologicalLocalComponentExponentsStatement
import Definitions.hex_74.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpehPartIsRun
import Definitions.hex_9e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStringForcesLongPart
import Definitions.hex_a5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpehInfMapSubEqSumTwists
import Definitions.hex_bb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeLinearFactorsRegroup
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModel
import Definitions.hex_41.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationOfHyp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GalAut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n c : ℕ} {π : Submodule ℂ (UA E n → ℂ)} {a d : Fin c → ℕ}
  {h : ∑ i, d i * a i = n} {P : ∀ i, CuspSub E (a i)} {ρ : ∀ i (w : HeightOneSpectrum (𝓞 E)), LocIrr w (a i)}
  {m : Fin c → (E →+* ℂ) → Multiset ℂ}

theorem GlobalTheory.GalAut.int_of_parts (hP : GlobalTheory.BcSpeh.Parts π a d h P ρ m) {τ : E →+* ℂ} {lam : DomWeight n}
    (hl : HasWeightAt π τ lam) (i : Fin c) {z : ℂ} (hz : z ∈ m i τ) {k : ℕ} (hk : k < d i) :
    ∃ j : ℤ, ((n : ℂ) - 1) / 2 - (z + (((d i : ℂ) - 1) / 2 - (k : ℂ))) = j := by sorry
