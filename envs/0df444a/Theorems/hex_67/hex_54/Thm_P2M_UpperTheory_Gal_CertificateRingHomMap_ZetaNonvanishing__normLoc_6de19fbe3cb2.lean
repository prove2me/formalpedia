-- Prove2me | Theorems.hex_67.hex_54.Thm_P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__normLoc_6de19fbe3cb2
-- name    : P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__normLoc_6de19fbe3cb2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T13:15:24.320333+00:00
-- url     : https://prove2.me/theorems/67549fdf-53b6-5b0e-ad18-d672e598bea7
-- title:
--   P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  norm Loc 6de19fbe3cb2: P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  norm Loc 6de19fbe3cb2
-- statement:
--   The P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  norm Loc 6de19fbe3cb2 construction uses the P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  norm Loc 6de19fbe3cb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/NormLoc.lean#L39-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/NormLoc.lean#L39-L62

import Definitions.hex_e0.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_QuadConjAlt
import Definitions.hex_82.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PolarizedPairBaseChangePolarizedSameWeight
import Definitions.hex_e7.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_NormLoc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange GroundTheory.Global.SemiLocal GroundTheory.Global.IdeleGroup

theorem P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__normLoc_6de19fbe3cb2 :
    UpperTheory.Gal.CertificateRingHomMap.ZetaNonvanishing₂.NormLoc := by sorry

alias «UpperTheory».«Gal».«CertificateRingHomMap».«ZetaNonvanishing₂».«normLoc» := P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__normLoc_6de19fbe3cb2
