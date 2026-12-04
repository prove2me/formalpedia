-- Prove2me | Theorems.hex_71.hex_61.Thm_Formalism_L2_Col_padA_mem_UAd
-- name    : Formalism.L2.Col.padA_mem_UAd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:20:59.768617+00:00
-- url     : https://prove2.me/theorems/71610d62-8781-51ee-a916-c07858277771
-- title:
--   Col: pad A mem UAd
-- statement:
--   The Col construction uses the pad A mem UAd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L103-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L103-L110

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.padA_mem_UAd (hc : CMData F E) {n : ℕ} {y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hy : y ∈ UAd hc n) :
    padA F E n y ∈ UAd hc (n + 1) := by sorry
