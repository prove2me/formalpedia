-- Prove2me | Theorems.hex_b4.hex_ad.Thm_Formalism_L2_Col_clPf_beta_blk
-- name    : Formalism.L2.Col.clPf_beta_blk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:04.295741+00:00
-- url     : https://prove2.me/theorems/b4adac29-e8aa-513d-9193-cefa79a59d9a
-- title:
--   Col: cl Pf beta blk
-- statement:
--   The Col construction uses the cl Pf beta blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L63-L74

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

theorem Formalism.L2.Col.clPf_beta_blk (hr : k₀ + rS < r) (ht : 0 < t) {i u : ℕ} (h : betaExponentOfRanks k₀ rS r t u = r + i) :
    r + i * t ≤ u ∧ u < r + i * t + t := by sorry
