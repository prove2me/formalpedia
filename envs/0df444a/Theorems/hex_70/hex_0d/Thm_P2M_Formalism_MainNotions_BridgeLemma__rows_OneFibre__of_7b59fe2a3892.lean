-- Prove2me | Theorems.hex_70.hex_0d.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_OneFibre__of_7b59fe2a3892
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_OneFibre__of_7b59fe2a3892
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:09:10.572751+00:00
-- url     : https://prove2.me/theorems/700d7acf-c9a1-4805-b738-a3c360e306ec
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows One Fibre  of 7b59fe2a3892: P2 M Formalism Main Notions Bridge Lemma  rows One Fibre  of 7b59fe2a3892
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows One Fibre  of 7b59fe2a3892 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows One Fibre  of 7b59fe2a3892 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L441-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L441-L477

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_OneFibre__of_7b59fe2a3892 (hT : wordPairTermInjective X Y) (hU : wordPairBetaUnique D u u') (hP : wordPairSymmetric X u u') :
    wordPairTermSingleFibre X Y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_OneFibre'_of» := P2M_Formalism_MainNotions_BridgeLemma__rows_OneFibre__of_7b59fe2a3892
