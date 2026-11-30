-- Prove2me | Theorems.hex_58.hex_e7.Thm_P2M_Formalism_MainNotions_BridgeLemma__smallTermBound_nonneg_6a62139ffe69
-- name    : P2M_Formalism_MainNotions_BridgeLemma__smallTermBound_nonneg_6a62139ffe69
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:29:41.499436+00:00
-- url     : https://prove2.me/theorems/58e7cb4d-d998-5b76-b308-c235599d8883
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  small Term Bound nonneg 6a62139ffe69: P2 M Formalism Main Notions Bridge Lemma  small Term Bound nonneg 6a62139ffe69
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  small Term Bound nonneg 6a62139ffe69 construction uses the P2 M Formalism Main Notions Bridge Lemma  small Term Bound nonneg 6a62139ffe69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneC.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneC.lean#L134-L137

import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Definitions.hex_a1.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneN
import Definitions.hex_36.hex_cf.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneA
import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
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

theorem P2M_Formalism_MainNotions_BridgeLemma__smallTermBound_nonneg_6a62139ffe69 (D : D7) (large₂ : SizeData₂ D) (hg : 0 ≤ gg D) (u u' : D.what₂.Word) (hC0 : 0 ≤ C0) :
    0 ≤ smallTermBound D large₂ u u' C0 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«smallTermBound_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__smallTermBound_nonneg_6a62139ffe69
