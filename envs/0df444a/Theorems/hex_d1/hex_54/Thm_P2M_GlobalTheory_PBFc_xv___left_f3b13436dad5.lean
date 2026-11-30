-- Prove2me | Theorems.hex_d1.hex_54.Thm_P2M_GlobalTheory_PBFc_xv___left_f3b13436dad5
-- name    : P2M_GlobalTheory_PBFc_xv___left_f3b13436dad5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:07:19.234375+00:00
-- url     : https://prove2.me/theorems/d154e930-7bfb-454c-9bab-af716bbea655
-- title:
--   P2 M Global Theory PBFc xv   left f3b13436dad5: P2 M Global Theory PBFc xv   left f3b13436dad5
-- statement:
--   The P2 M Global Theory PBFc xv   left f3b13436dad5 construction uses the P2 M Global Theory PBFc xv   left f3b13436dad5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L220-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L220-L232

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]
variable {E B : Spc} {U : Scheme.{0}} {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}

theorem P2M_GlobalTheory_PBFc_xv___left_f3b13436dad5 {n₁ : ℤ} (hn : n + 1 = n₁) (α : Cochain ((chains R).obj E) I n) (z : Cochain ((chains R).obj B) J m)
    (w : ℤ) (p r : ℕ) (x : Sx E p U) (v : Sx B r U) (s s' t : ℤ) (hs : -(p : ℤ) + n = s) (hs' : s + 1 = s')
    (ht : -(r : ℤ) + m = t) (h : s' + t = w) :
    μ.mul U s' t w h (Sec.map (I.d s s') (ev α p s hs U x)) (ev z r t ht U v) =
      xv μ (δ n n₁ α) z w p r x v - sg n₁ • bisimplexFunctionBoundaryFirst (xv μ α z w) p r x v := by sorry

alias «GlobalTheory».«PBFc».«xv_δ_left» := P2M_GlobalTheory_PBFc_xv___left_f3b13436dad5
