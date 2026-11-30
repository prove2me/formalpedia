-- Prove2me | Theorems.hex_ae.hex_f2.Thm_P2M_GlobalTheory_EtC_CupSpec_pv___right_87e7e4bdc4d4
-- name    : P2M_GlobalTheory_EtC_CupSpec_pv___right_87e7e4bdc4d4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:34:27.242434+00:00
-- url     : https://prove2.me/theorems/aef20e79-be77-47d9-ad19-1d64b6fb1e2c
-- title:
--   P2 M Global Theory Et C Cup Spec pv   right 87e7e4bdc4d4: P2 M Global Theory Et C Cup Spec pv   right 87e7e4bdc4d4
-- statement:
--   The P2 M Global Theory Et C Cup Spec pv   right 87e7e4bdc4d4 construction uses the P2 M Global Theory Et C Cup Spec pv   right 87e7e4bdc4d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L155-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L155-L166

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}

theorem P2M_GlobalTheory_EtC_CupSpec_pv___right_87e7e4bdc4d4 {m₁ : ℤ} (hm : m + 1 = m₁) (a : Cochain ((chains R).obj E) I n) (b : Cochain ((chains R).obj E) J m)
    (w : ℤ) (p r : ℕ) (y : Sx E p U) (z : Sx E r U) (s t t' : ℤ) (hs : -(p : ℤ) + n = s)
    (ht : -(r : ℤ) + m = t) (ht' : t + 1 = t') (h : s + t' = w) :
    μ.mul U s t' w h (ev a p s hs U y) (Sec.map (J.d t t') (ev b r t ht U z)) =
      pv μ a (δ m m₁ b) w p r y z - sg m₁ • bdR (pv μ a b w) p r y z := by sorry

alias «GlobalTheory».«EtC».«CupSpec».«pv_δ_right» := P2M_GlobalTheory_EtC_CupSpec_pv___right_87e7e4bdc4d4
