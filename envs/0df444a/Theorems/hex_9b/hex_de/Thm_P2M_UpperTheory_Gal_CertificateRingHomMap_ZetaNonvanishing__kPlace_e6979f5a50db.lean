-- Prove2me | Theorems.hex_9b.hex_de.Thm_P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__kPlace_e6979f5a50db
-- name    : P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__kPlace_e6979f5a50db
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:23.561063+00:00
-- url     : https://prove2.me/theorems/9bde38c5-efd5-51a6-8a0e-916080a80dac
-- title:
--   P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  k Place e6979f5a50db: P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  k Place e6979f5a50db
-- statement:
--   The P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  k Place e6979f5a50db construction uses the P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  k Place e6979f5a50db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/KPlace.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/KPlace.lean#L58-L63

import Definitions.hex_e0.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_QuadConjAlt
import Definitions.hex_54.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnipotentFundamentalDomain
import Definitions.hex_a9.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_KPlace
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

theorem P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__kPlace_e6979f5a50db :
    UpperTheory.Gal.CertificateRingHomMap.ZetaNonvanishing₂.KPlace := by sorry

alias «UpperTheory».«Gal».«CertificateRingHomMap».«ZetaNonvanishing₂».«kPlace» := P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__kPlace_e6979f5a50db
