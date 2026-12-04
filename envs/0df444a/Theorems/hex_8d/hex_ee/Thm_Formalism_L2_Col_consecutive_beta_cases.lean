-- Prove2me | Theorems.hex_8d.hex_ee.Thm_Formalism_L2_Col_consecutive_beta_cases
-- name    : Formalism.L2.Col.consecutive_beta_cases
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:20:32.208152+00:00
-- url     : https://prove2.me/theorems/8dee7ad8-9c3a-5aed-8618-a4be431d8306
-- title:
--   Col: consecutive beta cases
-- statement:
--   The Col construction uses the consecutive beta cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L517-L531
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L517-L531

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.consecutive_beta_cases {k₀ rS r t p px : ℕ} (hr : k₀ + rS < r) (hp1 : p + 1 < r)
    (hcons : symIdx k₀ rS (p + 1) = symIdx k₀ rS p + 1 ∨ p + 1 = k₀ + rS)
    (h1 : betaExponentOfRanks k₀ rS r t p ≤ betaExponentOfRanks k₀ rS r t px) (h2 : betaExponentOfRanks k₀ rS r t px ≤ betaExponentOfRanks k₀ rS r t (p + 1)) :
    px = p ∨ px = p + 1 ∨ (px < k₀ ∧ p + 1 = k₀ + rS) := by sorry
