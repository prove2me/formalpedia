-- Prove2me | Theorems.hex_94.hex_b4.Thm_Formalism_L2_SG_TriangularProducts_prod_block
-- name    : Formalism.L2.SG.TriangularProducts.prod_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:42:36.651728+00:00
-- url     : https://prove2.me/theorems/94b48626-721b-5a9f-b5e0-a82da652328c
-- title:
--   Triangular Products: prod block
-- statement:
--   The Triangular Products construction uses the prod block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L35-L61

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

theorem Formalism.L2.SG.TriangularProducts.prod_block {M : Type*} [CommMonoid M] (F : ℕ → M) (s : ℕ) :
    ∏ q ∈ ((range s) ×ˢ (range s)).filter (fun q => q.1 < q.2), F (q.2 - q.1) = ∏ m ∈ Ico 1 s, F m ^ (s - m) := by sorry
