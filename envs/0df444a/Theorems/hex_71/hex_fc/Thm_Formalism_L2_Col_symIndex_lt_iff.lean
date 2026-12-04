-- Prove2me | Theorems.hex_71.hex_fc.Thm_Formalism_L2_Col_symIndex_lt_iff
-- name    : Formalism.L2.Col.symIndex_lt_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:41.25659+00:00
-- url     : https://prove2.me/theorems/71fc18ed-e0fb-5794-96ac-7f38023baade
-- title:
--   Col: sym Index lt iff
-- statement:
--   The Col construction uses the sym Index lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L143-L145

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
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

theorem Formalism.L2.Col.symIndex_lt_iff {k₀ rS r p : ℕ} (hr : k₀ + rS ≤ r) : symIdx k₀ rS p < r ↔ p < r := by sorry
