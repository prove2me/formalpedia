-- Prove2me | Theorems.hex_58.hex_bc.Thm_Formalism_L2_Pj_partitionExtendByZero_antitone
-- name    : Formalism.L2.Pj.partitionExtendByZero_antitone
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:36:26.806643+00:00
-- url     : https://prove2.me/theorems/58bc1acf-50f2-5dea-bf99-083971bd2edd
-- title:
--   Pj: partition Extend By Zero antitone
-- statement:
--   The Pj construction uses the partition Extend By Zero antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PartitionExtendByZeroAntitone.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PartitionExtendByZeroAntitone.lean#L58-L63

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_4a.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EmbKCoe
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7}

theorem Formalism.L2.Pj.partitionExtendByZero_antitone {p : ℕ} {f : Fin p → ℕ} (hf : Antitone f) : Antitone (ext0 f) := by sorry
