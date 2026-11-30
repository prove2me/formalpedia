-- Prove2me | Theorems.hex_5b.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_PairSymm_holds_63bb933d16fb
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_PairSymm_holds_63bb933d16fb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:00.395433+00:00
-- url     : https://prove2.me/theorems/5bd41194-4635-52f7-a9ba-8049a691d7c2
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Pair Symm holds 63bb933d16fb: P2 M Formalism Main Notions Bridge Lemma  rows Pair Symm holds 63bb933d16fb
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Pair Symm holds 63bb933d16fb construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Pair Symm holds 63bb933d16fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L581-L602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L581-L602

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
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
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : TermTie D} {u u' : D.what₂.Word}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_PairSymm_holds_63bb933d16fb (X : TermTie D) (u u' : D.what₂.Word) : wordPairSymmetric X u u' := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_PairSymm_holds» := P2M_Formalism_MainNotions_BridgeLemma__rows_PairSymm_holds_63bb933d16fb
