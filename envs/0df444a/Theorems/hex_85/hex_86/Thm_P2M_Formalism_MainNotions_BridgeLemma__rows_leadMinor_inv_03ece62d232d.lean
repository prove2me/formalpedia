-- Prove2me | Theorems.hex_85.hex_86.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_leadMinor_inv_03ece62d232d
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_leadMinor_inv_03ece62d232d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:59:59.714178+00:00
-- url     : https://prove2.me/theorems/858620de-0f01-5999-8a73-9a64408705c0
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows lead Minor inv 03ece62d232d: P2 M Formalism Main Notions Bridge Lemma  rows lead Minor inv 03ece62d232d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows lead Minor inv 03ece62d232d construction uses the P2 M Formalism Main Notions Bridge Lemma  rows lead Minor inv 03ece62d232d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L143-L150

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_leadMinor_inv_03ece62d232d {Z Z₂ : GramM D} (h : ZEquiv Z Z₂) (l : ℕ) : leadMinorE Z₂ l = leadMinorE Z l := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_leadMinor_inv» := P2M_Formalism_MainNotions_BridgeLemma__rows_leadMinor_inv_03ece62d232d
