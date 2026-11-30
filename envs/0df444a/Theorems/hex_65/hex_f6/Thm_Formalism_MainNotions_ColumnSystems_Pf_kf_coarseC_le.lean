-- Prove2me | Theorems.hex_65.hex_f6.Thm_Formalism_MainNotions_ColumnSystems_Pf_kf_coarseC_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.kf_coarseC_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:47.178161+00:00
-- url     : https://prove2.me/theorems/65f6c62b-b9ec-5484-a08e-ccbe9edd526c
-- title:
--   Pf: kf coarse C le
-- statement:
--   The Pf construction uses the kf coarse C le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptFin.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptFin.lean#L13-L16

import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.kf_coarseC_le {s r p : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r) (i : Fin s) :
    coarseC p S aTop b i ≤ aTop i := by sorry
