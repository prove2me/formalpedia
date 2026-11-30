-- Prove2me | Theorems.hex_62.hex_b6.Thm_Formalism_L2_SG_TriangularProducts_blockIdx_eq_bi
-- name    : Formalism.L2.SG.TriangularProducts.blockIdx_eq_bi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:15:49.156211+00:00
-- url     : https://prove2.me/theorems/62b6e2d5-def2-45da-897d-d6bc4ccc1015
-- title:
--   Triangular Products: block Idx eq bi
-- statement:
--   The Triangular Products construction uses the block Idx eq bi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L14-L20

import Mathlib
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_79.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TriangularProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TriangularProducts

theorem Formalism.L2.SG.TriangularProducts.blockIdx_eq_bi : ∀ (L : List (ℂ × ℕ)) (p : ℕ), Formalism.MainNotions.S.blockIdx L p = bi (L.map Prod.snd) p
  := by sorry
