-- Prove2me | Theorems.hex_5f.hex_0b.Thm_Formalism_L2_Col_symIndex_of_le
-- name    : Formalism.L2.Col.symIndex_of_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:31:45.429316+00:00
-- url     : https://prove2.me/theorems/5f0bba2c-4362-5132-9b03-9d9dc19182e7
-- title:
--   Col: sym Index of le
-- statement:
--   The Col construction uses the sym Index of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L147-L149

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

theorem Formalism.L2.Col.symIndex_of_le {k₀ rS r p : ℕ} (hr : k₀ + rS ≤ r) (hp : r ≤ p) : symIdx k₀ rS p = p := by sorry
