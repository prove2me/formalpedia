-- Prove2me | Theorems.hex_56.hex_77.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_gen
-- name    : Formalism.MainNotions.InverseNormDecayBounds.decBd_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:16.403456+00:00
-- url     : https://prove2.me/theorems/5677bffb-c940-568e-8d58-e281730eb0e6
-- title:
--   Inverse Norm Decay Bounds: dec Bd gen
-- statement:
--   The Inverse Norm Decay Bounds construction uses the dec Bd gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/DecayZeroRight/NormDec.lean#L106-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/DecayZeroRight/NormDec.lean#L106-L126

import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InverseNormDecayBounds
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H] {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}

theorem Formalism.MainNotions.InverseNormDecayBounds.decBd_gen {σ : Formalism.FourierDecayAlt.B.Mat k r → (H →L[ℂ] H)} (hσ : IsDSHpk k r ε lam σ) {w0 : H} {a : ℝ}
    (ha : 0 ≤ a) (hD : DiagonalMatrixCoefficientPowerDecay σ w0 a) {y g : Formalism.FourierDecayAlt.B.Mat k r} (hy : y ∈ UH (Hpk k r))
    (hg : g ∈ UH (Hpk k r)) : DecBd σ a (σ y w0) (σ g w0) := by sorry
