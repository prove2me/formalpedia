-- Prove2me | Theorems.hex_b6.hex_f9.Thm_P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__quadConj_b7c709a78621
-- name    : P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__quadConj_b7c709a78621
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:47:33.744864+00:00
-- url     : https://prove2.me/theorems/b6f91922-3a92-51bb-bbce-cd48f1c7300d
-- title:
--   P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  quad Conj b7c709a78621: P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  quad Conj b7c709a78621
-- statement:
--   The P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  quad Conj b7c709a78621 construction uses the P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  quad Conj b7c709a78621 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/QuadConj.lean#L139-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/QuadConj.lean#L139-L153

import Definitions.hex_e0.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_QuadConjAlt
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_9b.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Conjugation
import Definitions.hex_6c.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_QuadConj
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.SplitPts (conjE)
open GroundTheory.Global.AdeleBaseChange (finiteAdeleMap)
open UpperTheory.Gal.CertificateRingHomMap UpperTheory.Gal.CertificateRingHomMap.ZetaNonvanishing₂
open scoped NumberField.AdeleRing
noncomputable section
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__quadConj_b7c709a78621 :
    UpperTheory.Gal.CertificateRingHomMap.ZetaNonvanishing₂.QuadConj := by sorry

alias «UpperTheory».«Gal».«CertificateRingHomMap».«ZetaNonvanishing₂».«quadConj» := P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__quadConj_b7c709a78621
