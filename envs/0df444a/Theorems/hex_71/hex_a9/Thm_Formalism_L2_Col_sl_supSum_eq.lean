-- Prove2me | Theorems.hex_71.hex_a9.Thm_Formalism_L2_Col_sl_supSum_eq
-- name    : Formalism.L2.Col.sl_supSum_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:17:04.777053+00:00
-- url     : https://prove2.me/theorems/71a949ef-3b84-5958-8e56-9c836699e79a
-- title:
--   Col: sl sup Sum eq
-- statement:
--   The Col construction uses the sl sup Sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L326-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L326-L356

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

theorem Formalism.L2.Col.sl_supSum_eq {n a : ℕ} (S : Finset ℕ) (A : Matrix (Fin n) (Fin n) κ) :
    supSum a S A = ∑ i ∈ Finset.range n,
      if i + 1 < a ∧ i ∈ S then (if h : i + 1 < n then A ⟨i, by omega⟩ ⟨i + 1, h⟩ else 0) else 0 := by sorry
