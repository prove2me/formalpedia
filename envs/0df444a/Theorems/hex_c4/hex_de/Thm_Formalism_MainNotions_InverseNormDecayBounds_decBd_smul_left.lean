-- Prove2me | Theorems.hex_c4.hex_de.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_smul_left
-- name    : Formalism.MainNotions.InverseNormDecayBounds.decBd_smul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:42.002538+00:00
-- url     : https://prove2.me/theorems/c4dee0a7-6cd8-59a3-ba0a-4eaba7ad3117
-- title:
--   Inverse Norm Decay Bounds: dec Bd smul left
-- statement:
--   The Inverse Norm Decay Bounds construction uses the dec Bd smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/DecayZeroRight/NormDec.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/DecayZeroRight/NormDec.lean#L94-L99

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

theorem Formalism.MainNotions.InverseNormDecayBounds.decBd_smul_left {σ : Formalism.FourierDecayAlt.B.Mat k r → (H →L[ℂ] H)} {a : ℝ} {u' u : H} (c : ℂ)
    (h : DecBd σ a u' u) : DecBd σ a (c • u') u := by sorry
