-- Prove2me | Theorems.hex_9f.hex_50.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_fibre_le_21e0c3964191
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_fibre_le_21e0c3964191
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:14.092337+00:00
-- url     : https://prove2.me/theorems/9f503627-3fcd-553b-89ec-87309e5ff9df
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows fibre le 21e0c3964191: P2 M Formalism Main Notions Bridge Lemma  rows fibre le 21e0c3964191
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows fibre le 21e0c3964191 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows fibre le 21e0c3964191 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L93-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L93-L131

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_fibre_le_21e0c3964191 (Z' Z'' : GramM D) (s : ℕ) (De : ℝ) (Λ : LatV D) (S : Finset (D.s.Pair u u'))
    (hS : ∀ p ∈ S, X.abelian₂ (D.s.pfst p) = Λ ∧ D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧
      ZEquiv (termGramMatrix X (D.s.pfst p)) Z' ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) Z'' ∧ D.s.s0 p = s ∧ pairDeterminant X p ≤ De) :
    ((S.card : ℕ) : ℕ∞) ≤ cntPairs D Λ ((Tu D u' : ℕ) : D.host.E) (lf D Y.F0) Z' Z'' s De := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_fibre_le» := P2M_Formalism_MainNotions_BridgeLemma__rows_fibre_le_21e0c3964191
