-- Prove2me | Theorems.hex_83.hex_ce.Thm_Formalism_L2_Col_sl_sum_range_ite
-- name    : Formalism.L2.Col.sl_sum_range_ite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:16:09.007909+00:00
-- url     : https://prove2.me/theorems/83ce13a5-beed-5a00-a10c-6baa6cdaaa6f
-- title:
--   Col: sl sum range ite
-- statement:
--   The Col construction uses the sl sum range ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L358-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L358-L364

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ K : Type} [CommRing κ] [Field K]

theorem Formalism.L2.Col.sl_sum_range_ite (n b : ℕ) (hb : b ≤ n) (f : ℕ → κ) :
    ∑ i ∈ Finset.range n, (if i < b then f i else 0) = ∑ i ∈ Finset.range b, f i := by sorry
