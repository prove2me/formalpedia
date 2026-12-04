-- Prove2me | Theorems.hex_b3.hex_71.Thm_Formalism_L2_Col_ocbPhi_sum_split
-- name    : Formalism.L2.Col.ocbPhi_sum_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:42:41.480975+00:00
-- url     : https://prove2.me/theorems/b371932b-4881-5c63-b592-f89f033bc87c
-- title:
--   Col: ocb Phi sum split
-- statement:
--   The Col construction uses the ocb Phi sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbPhiFIdxFPos.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbPhiFIdxFPos.lean#L38-L45

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV

theorem Formalism.L2.Col.ocbPhi_sum_split {R : Type} [CommRing R] (k₀ r : ℕ) (hk : 1 ≤ k₀) (hr : k₀ + 1 ≤ r) (M : ℕ → ℕ → R) :
    ∑ i ∈ Finset.range (r - 1), M i (i + 1) =
      (∑ i ∈ Finset.range (k₀ - 1), M i (i + 1) + ∑ i ∈ Finset.range (r - k₀ - 1), M (k₀ + i) (k₀ + i + 1)) + M (k₀ - 1) k₀ := by sorry
