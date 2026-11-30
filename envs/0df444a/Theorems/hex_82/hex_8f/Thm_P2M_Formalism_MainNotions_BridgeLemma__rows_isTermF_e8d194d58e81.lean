-- Prove2me | Theorems.hex_82.hex_8f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:52:39.991161+00:00
-- url     : https://prove2.me/theorems/828fbea5-b864-547e-affd-7ff6c14e915c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows is Term F e8d194d58e81: P2 M Formalism Main Notions Bridge Lemma  rows is Term F e8d194d58e81
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows is Term F e8d194d58e81 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows is Term F e8d194d58e81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L75-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L75-L86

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
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {X}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81 (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) : IsTermF D (X.abelian₂ t) (lf D Y.F0) (X.fl' t) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_isTermF» := P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81
