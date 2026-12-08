-- Prove2me | Theorems.hex_5d.hex_3f.Thm_Formalism_L2_Col_sl_sup_ins
-- name    : Formalism.L2.Col.sl_sup_ins
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:16:05.778693+00:00
-- url     : https://prove2.me/theorems/5d3fd3ff-2e24-559d-88ca-6448026e2c4a
-- title:
--   Col: sl sup ins
-- statement:
--   The Col construction uses the sl sup ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L366-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L366-L391

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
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

theorem Formalism.L2.Col.sl_sup_ins {r k c j : ℕ} (hr : r = k + j + c) (Y Mx : ℕ → ℕ → κ)
    (hY1 : ∀ i, i + 1 < k → Y i (i + 1) = Mx i (i + 1)) (hY2 : ∀ i, k ≤ i → i < k + c → Y i (i + 1) = 0)
    (hY3 : ∀ i, k + c ≤ i → Y i (i + 1) = Mx (i - c) (i - c + 1)) :
    ∑ i ∈ Finset.range r, (if i + 1 < r ∧ i + 1 ≠ k then Y i (i + 1) else 0) =
      ∑ i ∈ Finset.range (k - 1), Mx i (i + 1) + ∑ i ∈ Finset.range (j - 1), Mx (k + i) (k + i + 1) := by sorry
