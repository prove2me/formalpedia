-- Prove2me | Theorems.hex_d6.hex_5b.Thm_P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__normGlob_a8960979e629
-- name    : P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__normGlob_a8960979e629
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:18.109089+00:00
-- url     : https://prove2.me/theorems/d65bdeea-458a-5009-b623-6e4adf218765
-- title:
--   P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  norm Glob a8960979e629: P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  norm Glob a8960979e629
-- statement:
--   The P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  norm Glob a8960979e629 construction uses the P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  norm Glob a8960979e629 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/NormGlob.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/NormGlob.lean#L28-L40

import Definitions.hex_e0.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_QuadConjAlt
import Definitions.hex_67.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_NormGlob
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

theorem P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__normGlob_a8960979e629 :
    UpperTheory.Gal.CertificateRingHomMap.ZetaNonvanishing₂.NormGlob := by sorry

alias «UpperTheory».«Gal».«CertificateRingHomMap».«ZetaNonvanishing₂».«normGlob» := P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__normGlob_a8960979e629
