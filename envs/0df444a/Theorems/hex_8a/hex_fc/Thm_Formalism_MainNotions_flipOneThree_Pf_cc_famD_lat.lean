-- Prove2me | Theorems.hex_8a.hex_fc.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_famD_lat
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_famD_lat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:28.42453+00:00
-- url     : https://prove2.me/theorems/8afc98db-30ff-5ea0-a5b7-ed65afb589ed
-- title:
--   Pf: cc fam D lat
-- statement:
--   The Pf construction uses the cc fam D lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L244-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L244-L248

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
variable {p n' : ℕ} (R : RS p n') {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.cc_famD_lat (G : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) R.Kf) (hG : ∀ s, IsUnit (G s).det) (c : R.Kf)
    (hc : c ≠ 0) (s : Fin n') : IsLattice R.O (famD R.O G c s) := by sorry
