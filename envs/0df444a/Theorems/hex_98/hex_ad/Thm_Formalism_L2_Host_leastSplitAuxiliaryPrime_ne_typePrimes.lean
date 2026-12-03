-- Prove2me | Theorems.hex_98.hex_ad.Thm_Formalism_L2_Host_leastSplitAuxiliaryPrime_ne_typePrimes
-- name    : Formalism.L2.Host.leastSplitAuxiliaryPrime_ne_typePrimes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:23:44.48902+00:00
-- url     : https://prove2.me/theorems/98ad1c60-5b66-50e0-9e6f-aff3dd7a13b0
-- title:
--   Host: least Split Auxiliary Prime ne type Primes
-- statement:
--   The Host construction uses the least Split Auxiliary Prime ne type Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/LeastSplitAuxiliaryPrimeThetaChainSpec.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/LeastSplitAuxiliaryPrimeThetaChainSpec.lean#L32-L48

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

theorem Formalism.L2.Host.leastSplitAuxiliaryPrime_ne_typePrimes : AbsolutelyIrreducibleSpan.q0 D ≠ D.host.pde ∧ AbsolutelyIrreducibleSpan.q0 D ≠ D.host.pde' := by sorry
