-- Prove2me | Theorems.hex_75.hex_ae.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_Ar_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_Ar_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:58:41.520778+00:00
-- url     : https://prove2.me/theorems/75ae2e9c-d3ef-50f5-aa31-47dee8615fae
-- title:
--   Pf: cc Ar of
-- statement:
--   The Pf construction uses the cc Ar of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L68-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L68-L93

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

theorem Formalism.MainNotions.flipOneThree.Pf.cc_Ar_of {n' m : ℕ} (TT : Finset (Fin n')) (X : Fin n' → Fin (m + 1) → ℤ) (c : ℤ)
    (h : ∀ s ∈ TT, X s 0 = c ∧ X s (Fin.last m) = -c) (h0 : ∀ s, s ∉ TT → X s = 0) :
    Ar 1 X = TT.card * c ∧ Elast X = -(TT.card * c) := by sorry
