-- Prove2me | Theorems.hex_b5.hex_bc.Thm_Formalism_L2_Col_clPf_beta_eps
-- name    : Formalism.L2.Col.clPf_beta_eps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:26:44.967415+00:00
-- url     : https://prove2.me/theorems/b5bc2519-36fe-586a-8297-faed09dd7b4a
-- title:
--   Col: cl Pf beta eps
-- statement:
--   The Col construction uses the cl Pf beta eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L55-L61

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

theorem Formalism.L2.Col.clPf_beta_eps (hr : k₀ + rS < r) {p u : ℕ} (hp : p < k₀) (h1 : betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t u)
    (h2 : betaExponentOfRanks k₀ rS r t u ≤ betaExponentOfRanks k₀ rS r t (k₀ + rS)) (hu : u ≠ k₀ + rS) : u < k₀ := by sorry
