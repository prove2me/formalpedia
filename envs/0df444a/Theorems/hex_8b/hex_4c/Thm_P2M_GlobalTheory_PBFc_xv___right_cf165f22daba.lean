-- Prove2me | Theorems.hex_8b.hex_4c.Thm_P2M_GlobalTheory_PBFc_xv___right_cf165f22daba
-- name    : P2M_GlobalTheory_PBFc_xv___right_cf165f22daba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:08:53.711391+00:00
-- url     : https://prove2.me/theorems/8b4cc855-6af5-4b03-83ed-0064b0a9eb49
-- title:
--   P2 M Global Theory PBFc xv   right cf165f22daba: P2 M Global Theory PBFc xv   right cf165f22daba
-- statement:
--   The P2 M Global Theory PBFc xv   right cf165f22daba construction uses the P2 M Global Theory PBFc xv   right cf165f22daba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L234-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean#L234-L245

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

theorem P2M_GlobalTheory_PBFc_xv___right_cf165f22daba {m₁ : ℤ} (hm : m + 1 = m₁) (α : Cochain ((chains R).obj E) I n) (z : Cochain ((chains R).obj B) J m)
    (w : ℤ) (p r : ℕ) (x : Sx E p U) (v : Sx B r U) (s t t' : ℤ) (hs : -(p : ℤ) + n = s)
    (ht : -(r : ℤ) + m = t) (ht' : t + 1 = t') (h : s + t' = w) :
    μ.mul U s t' w h (ev α p s hs U x) (Sec.map (J.d t t') (ev z r t ht U v)) =
      xv μ α (δ m m₁ z) w p r x v - sg m₁ • bisimplexFunctionBoundarySecond (xv μ α z w) p r x v := by sorry

alias «GlobalTheory».«PBFc».«xv_δ_right» := P2M_GlobalTheory_PBFc_xv___right_cf165f22daba
