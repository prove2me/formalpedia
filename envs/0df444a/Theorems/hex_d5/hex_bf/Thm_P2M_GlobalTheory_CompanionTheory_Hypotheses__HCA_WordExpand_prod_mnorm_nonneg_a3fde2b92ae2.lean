-- Prove2me | Theorems.hex_d5.hex_bf.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_prod_mnorm_nonneg_a3fde2b92ae2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_prod_mnorm_nonneg_a3fde2b92ae2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:02:38.948852+00:00
-- url     : https://prove2.me/theorems/d5bf8fb3-25de-542b-8aef-ad7d2e158cfa
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand prod mnorm nonneg a3fde2b92ae2: P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand prod mnorm nonneg a3fde2b92ae2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand prod mnorm nonneg a3fde2b92ae2 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand prod mnorm nonneg a3fde2b92ae2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L100-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L100-L105

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_fa.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditive
import Definitions.hex_ce.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBound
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
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.WordExpand
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {d : ℕ} {b : Fin d → Matrix (Fin n) (Fin n) ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_prod_mnorm_nonneg_a3fde2b92ae2 (l : List (Matrix (Fin n) (Fin n) ℂ)) : 0 ≤ (l.map mnorm).prod := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«WordExpand».«prod_mnorm_nonneg» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_prod_mnorm_nonneg_a3fde2b92ae2
