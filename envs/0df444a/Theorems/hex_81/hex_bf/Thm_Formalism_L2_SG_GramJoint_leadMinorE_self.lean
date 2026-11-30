-- Prove2me | Theorems.hex_81.hex_bf.Thm_Formalism_L2_SG_GramJoint_leadMinorE_self
-- name    : Formalism.L2.SG.GramJoint.leadMinorE_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:39.898481+00:00
-- url     : https://prove2.me/theorems/81bf5167-e3fa-5bd4-8d2c-7ca4b2a42425
-- title:
--   Gram Joint: lead Minor E self
-- statement:
--   The Gram Joint construction uses the lead Minor E self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/GramJoint.lean#L92-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/GramJoint.lean#L92-L96

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GramJoint
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem Formalism.L2.SG.GramJoint.leadMinorE_self {K : Type} [Field K] [StarRing K] {N : ℕ}
    (Z : Matrix (Fin N) (Fin N) K) : leadMinorE Z N = Z.det := by sorry
