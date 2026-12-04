-- Prove2me | Theorems.hex_94.hex_00.Thm_Formalism_L2_Col_single_mem_partialFlag
-- name    : Formalism.L2.Col.single_mem_partialFlag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:29:23.1791+00:00
-- url     : https://prove2.me/theorems/9400fdde-aeb7-5eaa-b4ea-dee228da1978
-- title:
--   Col: single mem partial Flag
-- statement:
--   The Col construction uses the single mem partial Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BlockTriangularMulVecMemPartialFlag.lean#L48-L51

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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
variable {k : Type} [CommRing k]

theorem Formalism.L2.Col.single_mem_partialFlag {n c i : ℕ} (s : Fin (n + c)) (hs : s.1 < n + i) : (Pi.single s (1 : k) : Fin (n + c) → k) ∈ Loc.Ufl k n c i := by sorry
