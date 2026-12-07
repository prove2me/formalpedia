-- Prove2me | Theorems.hex_80.hex_31.Thm_Formalism_MainNotions_Gaps_FR_local_data_dimension_eq
-- name    : Formalism.MainNotions.Gaps.FR.local_data_dimension_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:17:14.687047+00:00
-- url     : https://prove2.me/theorems/80311b91-3ddb-57e6-888f-53554bcc3afd
-- title:
--   FR: local data dimension eq
-- statement:
--   The FR construction uses the local data dimension eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FibreRankGat.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FibreRankGat.lean#L20-L22

import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FR
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂.NZ
variable {R : Ranks} (H : Host R) {W : Type} (hcW : W → Tau2 R → HCParam R) (K : W → ClsPkg) (T : W → ℕ)
  (rOf : W → ℕ → ℕ) (eOf : ℕ → ℕ) (bs : W → ℕ → Set ↥(R.Psi)) (n : ℕ)

theorem Formalism.MainNotions.Gaps.FR.local_data_dimension_eq : ∀ u w h, (localDataAtPlace H hcW K T rOf eOf bs n u w h).d = Fintype.card ((K u).cls 0) * n := by sorry
