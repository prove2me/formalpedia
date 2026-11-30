-- Prove2me | Theorems.hex_9a.hex_81.Thm_P2M_Formalism_MainNotions_BridgeLemma__small_term_of_corank_one_pair_4a58d5a0259d
-- name    : P2M_Formalism_MainNotions_BridgeLemma__small_term_of_corank_one_pair_4a58d5a0259d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:29:48.656139+00:00
-- url     : https://prove2.me/theorems/9a819787-37ed-5a1a-8305-6e96bad0ee2a
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  small term of corank one pair 4a58d5a0259d: P2 M Formalism Main Notions Bridge Lemma  small term of corank one pair 4a58d5a0259d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  small term of corank one pair 4a58d5a0259d construction uses the P2 M Formalism Main Notions Bridge Lemma  small term of corank one pair 4a58d5a0259d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L195-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L195-L211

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

theorem P2M_Formalism_MainNotions_BridgeLemma__small_term_of_corank_one_pair_4a58d5a0259d (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A) (p : D.s.Pair u u') (hp : clsOne p)
    (hr1 : D.s.relevant (D.s.pfst p)) (hr2 : D.s.relevant (D.s.psnd p)) :
    IsSmallTerm Y (D.s.pfst p) ∨ IsSmallTerm Y (D.s.psnd p) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«small_term_of_corank_one_pair» := P2M_Formalism_MainNotions_BridgeLemma__small_term_of_corank_one_pair_4a58d5a0259d
