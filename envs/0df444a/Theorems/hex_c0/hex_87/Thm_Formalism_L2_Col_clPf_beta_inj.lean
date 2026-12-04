-- Prove2me | Theorems.hex_c0.hex_87.Thm_Formalism_L2_Col_clPf_beta_inj
-- name    : Formalism.L2.Col.clPf_beta_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:31:40.610048+00:00
-- url     : https://prove2.me/theorems/c087f6e7-3295-5424-a1ff-b98c81d1668a
-- title:
--   Col: cl Pf beta inj
-- statement:
--   The Col construction uses the cl Pf beta inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L19-L22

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

theorem Formalism.L2.Col.clPf_beta_inj (hr : k₀ + rS < r) {p u : ℕ} (hp : p < r) (h : betaExponentOfRanks k₀ rS r t u = betaExponentOfRanks k₀ rS r t p) : u = p := by sorry
