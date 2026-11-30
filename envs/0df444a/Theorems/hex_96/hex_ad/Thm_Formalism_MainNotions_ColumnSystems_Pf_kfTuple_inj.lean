-- Prove2me | Theorems.hex_96.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_kfTuple_inj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.kfTuple_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:45.774524+00:00
-- url     : https://prove2.me/theorems/96adcbfc-ad43-5bca-85f2-99b8ce50a109
-- title:
--   Pf: kf Tuple inj
-- statement:
--   The Pf construction uses the kf Tuple inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptFin.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KeptFin.lean#L22-L26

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

theorem Formalism.MainNotions.ColumnSystems.Pf.kfTuple_inj {s r : ℕ} : Function.Injective (@kfTuple s r) := by sorry
