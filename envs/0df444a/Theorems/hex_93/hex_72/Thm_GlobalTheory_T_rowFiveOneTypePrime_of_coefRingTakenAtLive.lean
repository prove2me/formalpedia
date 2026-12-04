-- Prove2me | Theorems.hex_93.hex_72.Thm_GlobalTheory_T_rowFiveOneTypePrime_of_coefRingTakenAtLive
-- name    : GlobalTheory.T.rowFiveOneTypePrime_of_coefRingTakenAtLive
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:52:56.758054+00:00
-- url     : https://prove2.me/theorems/9372064f-8fd6-5297-a9d0-5571b8dfdc48
-- title:
--   T: row Five One Type Prime of coef Ring Taken At Live
-- statement:
--   The T construction uses the row Five One Type Prime of coef Ring Taken At Live property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowFiveOneTypePrimeOfCoefRingTakenAtLiveStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowFiveOneTypePrimeOfCoefRingTakenAtLiveStatement.lean#L9-L10

import Mathlib
import Definitions.hex_98.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneTypePrimeOfCoefRingTakenAtLive
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneTypePrimeOfCoefRingTakenAtLiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rowFiveOneTypePrime_of_coefRingTakenAtLive : GlobalTheory.TwSys.Cheb → ∀ D : D7, AutomorphicSideWildInertia.ResidualIrreducibleGood D → TakenAll D → TypePrimeCongruences.TypePrimeWildIdempotentChoice D := by sorry
