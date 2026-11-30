-- Prove2me | Theorems.hex_7a.hex_45.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_count_f72e42390387
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_count_f72e42390387
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:05:35.270601+00:00
-- url     : https://prove2.me/theorems/7a45b6d5-0969-466b-bf5d-8667de399112
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows count f72e42390387: P2 M Formalism Main Notions Bridge Lemma  rows count f72e42390387
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows count f72e42390387 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows count f72e42390387 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L171-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsCnt.lean#L171-L186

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
open Classical

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_count_f72e42390387 {C' Cl Cg cb Cu cT CT C0 A Ad C : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hC3 : UnitaryVolumeMass.MeanFlagPairCount D large₂ u u' C' Cl Cg cb Cu cT CT C0 A Ad C) (Z' Z'' : GramM D) (hZ' : RelZ D Z') (hZ'' : RelZ D Z'')
    (s : ℕ) (hs : 2 ≤ s) (hsk : s ≤ D.R.k) (De : ℝ) (hDe1 : 1 ≤ De)
    (hDe2 : De ≤ (HHZ D large₂.sc.b C Z' * HHZ D large₂.sc.b C Z'') ^ Ad) (hB : 0 ≤ wordSublatticeTripleBound D large₂ u C Z' Z'' s De)
    (S : Finset (D.s.Pair u u'))
    (hS : ∀ p ∈ S, D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0 ∧
      ZEquiv (termGramMatrix X (D.s.pfst p)) Z' ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) Z'' ∧ D.s.s0 p = s ∧ pairDeterminant X p ≤ De) :
    ∑ p ∈ S, X.wRow p ≤ massRows D Y.F0 Y.what₂ * wordSublatticeTripleBound D large₂ u C Z' Z'' s De := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_count» := P2M_Formalism_MainNotions_BridgeLemma__rows_count_f72e42390387
