-- Prove2me | Theorems.hex_59.hex_e8.Thm_P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__cenEx_6ea8d41c1f4a
-- name    : P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__cenEx_6ea8d41c1f4a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:42:20.13813+00:00
-- url     : https://prove2.me/theorems/59e81266-025c-528f-a13d-5bea5312413c
-- title:
--   P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  cen Ex 6ea8d41c1f4a: P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  cen Ex 6ea8d41c1f4a
-- statement:
--   The P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  cen Ex 6ea8d41c1f4a construction uses the P2 M Upper Theory Gal Certificate Ring Hom Map Zeta Nonvanishing  cen Ex 6ea8d41c1f4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/SpanAbsNorm.lean#L156-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/CyclotomicConjugation/SpanAbsNorm.lean#L156-L191

import Definitions.hex_e0.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_QuadConjAlt
import Definitions.hex_6c.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_QuadConj
import Definitions.hex_a9.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_KPlace
import Definitions.hex_69.hex_39.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_ConjLoc
import Definitions.hex_82.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PolarizedPairBaseChangePolarizedSameWeight
import Definitions.hex_60.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CyclotomicConjugation_SpanAbsNorm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open UpperTheory.Gal.CertificateRingHomMap.ZetaNonvanishing₂.CentralCharacterExamples

theorem P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__cenEx_6ea8d41c1f4a :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n d : ℕ) (x : E), 0 < d → x ^ 2 = -(d : E) → ∀ w : Plc E,
          ∃ z : GUf E n, IsCen x w z ∧ (∀ g, z * g = g * z) ∧ (¬ SameK x (cj w) w → ∀ v : Plc ℚ,
            Valued.v (((sim z : AfQˣ) : AfQ) v) = Valued.v ((Ideal.absNorm w.asIdeal : ℕ) : v.adicCompletion ℚ)) := by sorry

alias «UpperTheory».«Gal».«CertificateRingHomMap».«ZetaNonvanishing₂».«cenEx» := P2M_UpperTheory_Gal_CertificateRingHomMap_ZetaNonvanishing__cenEx_6ea8d41c1f4a
