-- Prove2me | Theorems.hex_a9.hex_1a.Thm_Formalism_MainNotions_InverseNormDecayBounds_decBd_smul_right
-- name    : Formalism.MainNotions.InverseNormDecayBounds.decBd_smul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:24.517983+00:00
-- url     : https://prove2.me/theorems/a91a6eb4-2aa9-501b-9f0b-ddc415024211
-- title:
--   Inverse Norm Decay Bounds: dec Bd smul right
-- statement:
--   The Inverse Norm Decay Bounds construction uses the dec Bd smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/DecayZeroRight/NormDec.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/DecayZeroRight/NormDec.lean#L87-L92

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

theorem Formalism.MainNotions.InverseNormDecayBounds.decBd_smul_right {σ : Formalism.FourierDecayAlt.B.Mat k r → (H →L[ℂ] H)} {a : ℝ} {u' u : H} (c : ℂ)
    (h : DecBd σ a u' u) : DecBd σ a u' (c • u) := by sorry
