-- Prove2me | Theorems.hex_b7.hex_fb.Thm_P2M_UpperTheory_GalN_V_csdN__702e86e2ab53
-- name    : P2M_UpperTheory_GalN_V_csdN__702e86e2ab53
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:35:41.914458+00:00
-- url     : https://prove2.me/theorems/b7fbdeec-307f-5aed-bce3-52068c1337b9
-- title:
--   P2 M Upper Theory Gal N V csd N  702e86e2ab53: P2 M Upper Theory Gal N V csd N  702e86e2ab53
-- statement:
--   The P2 M Upper Theory Gal N V csd N  702e86e2ab53 construction uses the P2 M Upper Theory Gal N V csd N  702e86e2ab53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/AdmissibleRankThreeStrengthen.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/AdmissibleRankThreeStrengthen.lean#L46-L47

import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_IsAutomorphicOverImagQuad
import Definitions.hex_a9.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Wold
import Definitions.hex_d5.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_CountRankThree
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_SafeUGap
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Definitions.hex_c7.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CentralResidueGroups_UnderCPl
import Definitions.hex_ad.hex_39.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_AdmissibleRankThreeStrengthen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem P2M_UpperTheory_GalN_V_csdN__702e86e2ab53 [IsCMField F] [IsAlgClosure F Ω] (_ : Hypotheses₂) (_ : 1 ≤ n) {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)}
    (h : IsAutCsdN ι r) : IsAutCsdN ι r := by sorry

alias «UpperTheory».«GalN».«V».«csdN'» := P2M_UpperTheory_GalN_V_csdN__702e86e2ab53
