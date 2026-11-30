-- Prove2me | Theorems.hex_98.hex_52.Thm_Formalism_L2_SG_LocVolKap_alp_last
-- name    : Formalism.L2.SG.LocVolKap.alp_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:51.146122+00:00
-- url     : https://prove2.me/theorems/98520f79-5a7d-524c-bcc9-3476698784d7
-- title:
--   Loc Vol Kap: alp last
-- statement:
--   The Loc Vol Kap construction uses the alp last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L378-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L378-L379

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.BasicNotions
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.LocVolKap.alp_last (v : PlX X) (r : ℕ) : alp v r (Fin.last r) = 1 := by sorry
