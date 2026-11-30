-- Prove2me | Theorems.hex_b3.hex_31.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_lo
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_lo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:13:01.097419+00:00
-- url     : https://prove2.me/theorems/b331d9fe-1152-5af2-b49d-4684bfdcc294
-- title:
--   Pf: cc lo
-- statement:
--   The Pf construction uses the cc lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L131-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L131-L145

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.flipOneThree.Pf.cc_lo {n' mm : ℕ} (TT : Finset (Fin n')) (ccl : ℕ) (aw bw : Fin n' → ℤ)
    (lam0 : Fin n' → Fin (mm + 1 + 1) → ℤ) (A B : TT → ℕ) (hBase : IsBaseWeight TT aw bw ccl lam0)
    (hzero : ∀ s, s ∉ TT → lam0 s = 0) (hAB : ∀ s : TT, (A s : ℤ) = aw s - ccl ∧ (B s : ℤ) = bw s - ccl) :
    (∀ s ∈ TT, (lam0 - flatW (mm + 1) A B) s 0 = ccl ∧ (lam0 - flatW (mm + 1) A B) s (Fin.last (mm + 1)) = -(ccl : ℤ)) ∧
    (∀ s, s ∉ TT → (lam0 - flatW (mm + 1) A B) s = 0) := by sorry
