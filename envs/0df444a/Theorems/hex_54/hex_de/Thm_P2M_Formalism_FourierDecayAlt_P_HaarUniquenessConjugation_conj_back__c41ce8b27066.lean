-- Prove2me | Theorems.hex_54.hex_de.Thm_P2M_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_conj_back__c41ce8b27066
-- name    : P2M_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_conj_back__c41ce8b27066
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:56:13.150935+00:00
-- url     : https://prove2.me/theorems/54de7c2e-e5b9-4fb4-8e39-8371b13095b4
-- title:
--   P2 M Formalism Fourier Decay Alt P Haar Uniqueness Conjugation conj back  c41ce8b27066: P2 M Formalism Fourier Decay Alt P Haar Uniqueness Conjugation conj back  c41ce8b27066
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Haar Uniqueness Conjugation conj back  c41ce8b27066 construction uses the P2 M Formalism Fourier Decay Alt P Haar Uniqueness Conjugation conj back  c41ce8b27066 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HaarUniquenessConjugation.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HaarUniquenessConjugation.lean#L34-L37

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_15.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LiftErrorLocal
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HaarUniquenessConjugation
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {P : Mat k r}

theorem P2M_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_conj_back__c41ce8b27066 (hP : IsUnit P.det) (U : Mat k r) : P⁻¹ * (P * U * P⁻¹) * P = U := by sorry

alias «Formalism».«FourierDecayAlt».«P».«HaarUniquenessConjugation».«conj_back'» := P2M_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_conj_back__c41ce8b27066
