-- Prove2me | Theorems.hex_6f.hex_3d.Thm_GlobalTheory_TwExportTop_twistAllPowers_of_galoisCohomology_classField
-- name    : GlobalTheory.TwExportTop.twistAllPowers_of_galoisCohomology_classField
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:49:00.563212+00:00
-- url     : https://prove2.me/theorems/6f3debe7-b7c2-53f9-92c0-01cf3f5153b7
-- title:
--   Tw Export Top: twist All Powers of galois Cohomology class Field
-- statement:
--   The Tw Export Top construction uses the twist All Powers of galois Cohomology class Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistAllPowersOfGaloisCohomologyClassField.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistAllPowersOfGaloisCohomologyClassField.lean#L20-L30

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_4e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistTheoremAllPowersOfSelmerSupLattice
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Definitions.hex_7d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualityDimOfLocalTheorem
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBoundOfAuxiliaryPrimesOddStatement
import Definitions.hex_a7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundModTwoUniformizerAtTwoOfChebotarevStatement
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerPresentationMatrixOfGaloisCohomologyStatement
import Definitions.hex_9d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistAllPowersOfGaloisCohomologyClassField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LiftLeaf GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Published
open GlobalTheory GlobalTheory.TwExportTop

theorem GlobalTheory.TwExportTop.twistAllPowers_of_galoisCohomology_classField :
    Cheb → PoitouTateTotallyComplex → CohDimTwo → TameLocal → LocalFiniteness → LocalTateDuality → LocalEulerChar → GlobalFiniteness → GlobalEulerChar → UnramifiedOrthogonality → BlochKatoReduction.Gen.ArchimedeanSignatureMatching → GreenbergWiles → RayCharacterArtin → ∀ (D : D7) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ), LocalSituation.Conclusion5 D → BlochKatoReduction.adm1 (BlochKatoReduction.bk0 D) → BlochKatoReduction.adm2 D → BlochKatoReduction.adm8 D → AllGood D.nexp → D.nexp.sig_all → BlochKatoReduction.adm9 D N0 → BlochKatoReduction.adm10 D → GlobalTheory.UnivChar.IsUnivChar D.nexp → OffRange D → ThURel D.nexp → IntegralHeckeForms.TwistedSeriesSpecialisation D.nexp → IntegralHeckeForms.admT4 D.nexp E → TypeKept E → UnivSup D E → SupG D → SupFull D → SupHk D → CommG D → HkComm D → HkSS D → ∀ i, D.ntw.NonzeroIndexPlace i → goodTwistExistsAllCoprimePowers D.nexp (BlochKatoReduction.bk0 D) E N0 i := by sorry
