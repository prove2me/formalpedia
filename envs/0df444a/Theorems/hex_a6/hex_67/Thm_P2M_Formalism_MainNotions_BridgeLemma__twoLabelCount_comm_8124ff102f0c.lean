-- Prove2me | Theorems.hex_a6.hex_67.Thm_P2M_Formalism_MainNotions_BridgeLemma__twoLabelCount_comm_8124ff102f0c
-- name    : P2M_Formalism_MainNotions_BridgeLemma__twoLabelCount_comm_8124ff102f0c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:29:49.307159+00:00
-- url     : https://prove2.me/theorems/a66731c2-6c30-51a7-9ee7-a8b88ee6605d
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  two Label Count comm 8124ff102f0c: P2 M Formalism Main Notions Bridge Lemma  two Label Count comm 8124ff102f0c
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  two Label Count comm 8124ff102f0c construction uses the P2 M Formalism Main Notions Bridge Lemma  two Label Count comm 8124ff102f0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L98-L100

import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__twoLabelCount_comm_8124ff102f0c (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (c : ℝ) (x y : GramM D) :
    twoLabelCount D large₂ u u' c x y = twoLabelCount D large₂ u u' c y x := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«twoLabelCount_comm» := P2M_Formalism_MainNotions_BridgeLemma__twoLabelCount_comm_8124ff102f0c
