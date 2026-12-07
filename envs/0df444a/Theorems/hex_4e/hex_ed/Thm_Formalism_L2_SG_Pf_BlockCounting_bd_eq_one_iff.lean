-- Prove2me | Theorems.hex_4e.hex_ed.Thm_Formalism_L2_SG_Pf_BlockCounting_bd_eq_one_iff
-- name    : Formalism.L2.SG.Pf.BlockCounting.bd_eq_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:49.559229+00:00
-- url     : https://prove2.me/theorems/4eed33c1-3b5d-5e52-9610-60f9f8b00d56
-- title:
--   Block Counting: bd eq one iff
-- statement:
--   The Block Counting construction uses the bd eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BlockCounting.lean#L121-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BlockCounting.lean#L121-L136

import Definitions.hex_99.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockRetr
import Definitions.hex_f4.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ToCellSurj
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_70.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUpUniMul
import Definitions.hex_36.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockCounting
import Theorems.hex_d0.hex_2a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockCounting
open Formalism.MainNotions.S Matrix
variable {R : Type} [CommRing R] {n : ℕ} (a : Loc.Pt R n)
variable {a}

theorem Formalism.L2.SG.Pf.BlockCounting.bd_eq_one_iff {x : Matrix (Fin n) (Fin n) R} (hx : IsLoUni x) :
    bd a x = 1 ↔ ∀ i j : Fin n, i ≠ j → bk a i = bk a j → x i j = 0 := by sorry
