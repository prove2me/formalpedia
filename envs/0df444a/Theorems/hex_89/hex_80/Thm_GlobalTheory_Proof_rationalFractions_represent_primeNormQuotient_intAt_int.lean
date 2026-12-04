-- Prove2me | Theorems.hex_89.hex_80.Thm_GlobalTheory_Proof_rationalFractions_represent_primeNormQuotient_intAt_int
-- name    : GlobalTheory.Proof.rationalFractions_represent_primeNormQuotient.intAt_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:54:08.344651+00:00
-- url     : https://prove2.me/theorems/898061a7-9913-582b-85ae-d749def8b1f3
-- title:
--   rational Fractions represent prime Norm Quotient: int At int
-- statement:
--   The rational Fractions represent prime Norm Quotient construction uses the int At int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RationalFractionsRepresentPrimeNormQuotient.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RationalFractionsRepresentPrimeNormQuotient.lean#L19-L20

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.rationalFractions_represent_primeNormQuotient
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.Proof.IntegralPowerExpansion
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Proof.rationalFractions_represent_primeNormQuotient.intAt_int (P : HeightOneSpectrum (𝓞 E)) (n : ℤ) : IntAt P (n : E) := by sorry
