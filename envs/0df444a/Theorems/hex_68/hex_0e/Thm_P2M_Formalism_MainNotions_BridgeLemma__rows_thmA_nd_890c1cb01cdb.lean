-- Prove2me | Theorems.hex_68.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_nd_890c1cb01cdb
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_nd_890c1cb01cdb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:11.413149+00:00
-- url     : https://prove2.me/theorems/680e6d03-e61e-5b72-a1e4-d63cfad033a3
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows thm A nd 890c1cb01cdb: P2 M Formalism Main Notions Bridge Lemma  rows thm A nd 890c1cb01cdb
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows thm A nd 890c1cb01cdb construction uses the P2 M Formalism Main Notions Bridge Lemma  rows thm A nd 890c1cb01cdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L30-L41

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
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
include Y

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_nd_890c1cb01cdb (hThA : VanishingOnXAndXPlus.adm14 D u u') (hSt : Cnt.Stand D u u') (hG0 : @LatticeDeterminantFactorization D X u u') (p : D.s.Pair u u')
    (hG1 : D.s.Gterm (D.s.pfst p) ≠ 0) (hG2 : D.s.Gterm (D.s.psnd p) ≠ 0) (hs : 2 ≤ D.s.s0 p) (hnd : ndP X p) :
    pairDeterminant X p ≤ (2 / gg D) ^ ((D.s.s0 p - 1) * D.R.f) *
      Real.sqrt (wordPairGramProduct D u u' (termGramMatrix X (D.s.pfst p)) * wordPairGramProduct D u u' (termGramMatrix X (D.s.psnd p))) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_thmA_nd» := P2M_Formalism_MainNotions_BridgeLemma__rows_thmA_nd_890c1cb01cdb
