-- Prove2me | Theorems.hex_6e.hex_9e.Thm_GlobalTheory_CoefSpace_Conj_wt_rev
-- name    : GlobalTheory.CoefSpace.Conj.wt_rev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:48:25.47474+00:00
-- url     : https://prove2.me/theorems/6e9ebc9a-32a1-53d4-b165-9415ae022b2d
-- title:
--   Conj: wt rev
-- statement:
--   The Conj construction uses the wt rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHCTypeUConj.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHCTypeUConj.lean#L65-L75

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_8e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHCTypeUConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open GlobalTheory GlobalTheory.CoefSpace GlobalTheory.CoefSpace.Conj
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.CoefSpace.Conj.wt_rev (hπ : IsURepOn (UJset (allPos k)) π) {μ : Fin k → ℝ} {v : H} (hv0 : v ≠ 0)
    (hv : IsWtOn (Formalism.REAL.Kset (allPos k)) π μ v) :
    π (revM k) v ≠ 0 ∧ IsWtOn (Formalism.REAL.Kset (allPos k)) π (fun a => μ (Fin.rev a)) (π (revM k) v) := by sorry
