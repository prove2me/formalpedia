-- Prove2me | Theorems.hex_75.hex_85.Thm_GlobalTheory_ExpImage_LowTerms_Ks_le_Kinf
-- name    : GlobalTheory.ExpImage.LowTerms.Ks_le_Kinf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:09:56.830666+00:00
-- url     : https://prove2.me/theorems/7585c669-2f48-593b-aea2-1538aea9b0c1
-- title:
--   Low Terms: Ks le Kinf
-- statement:
--   The Low Terms construction uses the Ks le Kinf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExpStarOfLowTermsRemoved.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExpStarOfLowTermsRemoved.lean#L36-L37

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_3c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralCocycleOfGeneratorAndFixingStatement
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpStarOfLowTermsRemoved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage GlobalTheory.ExpImage.LowTerms
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}

theorem GlobalTheory.ExpImage.LowTerms.Ks_le_Kinf (K : FinExt l) (s : ℕ) : Ks K s ≤ Kinf K := by sorry
