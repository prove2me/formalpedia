-- Prove2me | Theorems.hex_53.hex_53.Thm_Formalism_L2_Col_ob2Beta_lt
-- name    : Formalism.L2.Col.ob2Beta_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:20:18.233418+00:00
-- url     : https://prove2.me/theorems/53537efb-ee61-54f2-8979-eba8845218a8
-- title:
--   Col: ob2 Beta lt
-- statement:
--   The Col construction uses the ob2 Beta lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L170-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L170-L208

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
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

theorem Formalism.L2.Col.ob2Beta_lt {k₀ rS r t s p p' : ℕ} (hr : k₀ + rS < r) (hs : s < r ∨ ∃ i, s = r + i * t)
    (h1 : symIdx k₀ rS p' < LocE.bd5 k₀ rS s) (h2 : LocE.bd5 k₀ rS s ≤ symIdx k₀ rS p) :
    betaExponentOfRanks k₀ rS r t p' < betaExponentOfRanks k₀ rS r t p := by sorry
