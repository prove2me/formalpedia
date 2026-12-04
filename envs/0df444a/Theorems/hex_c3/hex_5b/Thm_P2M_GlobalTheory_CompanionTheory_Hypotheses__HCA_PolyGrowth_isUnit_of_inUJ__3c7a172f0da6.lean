-- Prove2me | Theorems.hex_c3.hex_5b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_isUnit_of_inUJ__3c7a172f0da6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_isUnit_of_inUJ__3c7a172f0da6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:05:08.413576+00:00
-- url     : https://prove2.me/theorems/c35b9333-94dd-5e89-befc-21e305108554
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth is Unit of in UJ  3c7a172f0da6: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth is Unit of in UJ  3c7a172f0da6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth is Unit of in UJ  3c7a172f0da6 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth is Unit of in UJ  3c7a172f0da6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L52-L56

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.PolyGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_isUnit_of_inUJ__3c7a172f0da6 {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) : IsUnit g := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«isUnit_of_inUJ'» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_isUnit_of_inUJ__3c7a172f0da6
