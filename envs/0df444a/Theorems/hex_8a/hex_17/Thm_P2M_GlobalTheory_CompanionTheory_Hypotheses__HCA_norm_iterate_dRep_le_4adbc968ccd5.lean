-- Prove2me | Theorems.hex_8a.hex_17.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_norm_iterate_dRep_le_4adbc968ccd5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_norm_iterate_dRep_le_4adbc968ccd5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:49.768483+00:00
-- url     : https://prove2.me/theorems/8a17e896-6b3b-5561-97f3-c660902507e5
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA norm iterate d Rep le 4adbc968ccd5: P2 M Global Theory Companion Theory Hypotheses  HCA norm iterate d Rep le 4adbc968ccd5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA norm iterate d Rep le 4adbc968ccd5 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA norm iterate d Rep le 4adbc968ccd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L148-L160

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeries
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_norm_iterate_dRep_le_4adbc968ccd5 {C : ℝ}
    (hb : ∀ l : List (Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ l, X ∈ HCSS.lieOf G) →
      ‖l.foldr (dRep π) v‖ ≤ C ^ (l.length + 1) * l.length.factorial * (l.map mnorm).prod)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) (m : ℕ) :
    ‖(dRep π X)^[m] v‖ ≤ C ^ (m + 1) * m.factorial * mnorm X ^ m := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«norm_iterate_dRep_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_norm_iterate_dRep_le_4adbc968ccd5
