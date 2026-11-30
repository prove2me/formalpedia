-- Prove2me | Theorems.hex_8c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_T1_lat_charpoly_blockDiagonal
-- name    : ReciprocityTheory.ChartRestriction.T1.lat_charpoly_blockDiagonal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:58:46.943777+00:00
-- url     : https://prove2.me/theorems/8cc7ec0e-ffd2-435c-993c-21b45eb218b9
-- title:
--   T1: lat charpoly block Diagonal
-- statement:
--   The T1 construction uses the lat charpoly block Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/Lattices/LatUnrCharA.lean#L9-L22

import Mathlib
import Definitions.hex_49.hex_83.Def_ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.T1
open NumberField IsDedekindDomain Polynomial

theorem ReciprocityTheory.ChartRestriction.T1.lat_charpoly_blockDiagonal {R n o : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype o]
    [DecidableEq o] (M : o → Matrix n n R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by sorry
