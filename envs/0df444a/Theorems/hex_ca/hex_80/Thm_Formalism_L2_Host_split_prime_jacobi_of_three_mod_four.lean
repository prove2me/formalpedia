-- Prove2me | Theorems.hex_ca.hex_80.Thm_Formalism_L2_Host_split_prime_jacobi_of_three_mod_four
-- name    : Formalism.L2.Host.split_prime_jacobi_of_three_mod_four
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:08.085817+00:00
-- url     : https://prove2.me/theorems/ca80f387-b161-5fef-a485-74c0f8899fbf
-- title:
--   Host: split prime jacobi of three mod four
-- statement:
--   The Host construction uses the split prime jacobi of three mod four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/LeastSplitAuxiliaryPrimeThetaChainSpec.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/LeastSplitAuxiliaryPrimeThetaChainSpec.lean#L67-L76

import Definitions.hex_df.hex_b1.Def_Formalism_LocalToGlobal_UnitaryNorms_ArtGCut
import Definitions.hex_f8.hex_f1.Def_Formalism_LocalToGlobal_UnitaryNorms_JointCut
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions
variable (D : D7)

theorem Formalism.L2.Host.split_prime_jacobi_of_three_mod_four {m : ℕ} (hm : m.Prime) (hm4 : m % 4 = 3) (hdv : m ∣ LevelStarExponents.condE D) :
    jacobiSym (-(m : ℤ)) (AbsolutelyIrreducibleSpan.q0 D) = 1 := by sorry
