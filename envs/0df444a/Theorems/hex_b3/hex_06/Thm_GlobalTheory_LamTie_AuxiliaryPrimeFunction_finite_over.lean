-- Prove2me | Theorems.hex_b3.hex_06.Thm_GlobalTheory_LamTie_AuxiliaryPrimeFunction_finite_over
-- name    : GlobalTheory.LamTie.AuxiliaryPrimeFunction.finite_over
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:37:44.613339+00:00
-- url     : https://prove2.me/theorems/b3062333-480d-5afd-a005-45668f765ff8
-- title:
--   Auxiliary Prime Function: finite over
-- statement:
--   The Auxiliary Prime Function construction uses the finite over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAuxiliaryHyperbolicVectors.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAuxiliaryHyperbolicVectors.lean#L25-L29

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitsInCMFieldPlaceBelowOfCompletelySplit
import Definitions.hex_27.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeOfMemChiGridBadPlaces
import Definitions.hex_3b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryHyperbolicVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LamTie GlobalTheory.LamTie.AuxiliaryPrimeFunction
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory.GridChars GlobalTheory.CMVal
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.LamTie.AuxiliaryPrimeFunction.finite_over {p : ℕ} (hp : p.Prime) : {w : HeightOneSpectrum (𝓞 L) | (p : 𝓞 L) ∈ w.asIdeal}.Finite := by sorry
