-- Prove2me | Theorems.hex_a1.hex_82.Thm_Formalism_L2_Col_clPf_beta_lt_blk
-- name    : Formalism.L2.Col.clPf_beta_lt_blk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:21.14054+00:00
-- url     : https://prove2.me/theorems/a1821725-de00-5e0c-9e44-9d0dbf4e0970
-- title:
--   Col: cl Pf beta lt blk
-- statement:
--   The Col construction uses the cl Pf beta lt blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L46-L53

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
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
variable {k₀ rS r t : ℕ}

theorem Formalism.L2.Col.clPf_beta_lt_blk (hr : k₀ + rS < r) (ht : 0 < t) {J u : ℕ} (hu : u < r + J * t) :
    betaExponentOfRanks k₀ rS r t u < r + J := by sorry
