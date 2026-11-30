-- Prove2me | Theorems.hex_84.hex_6e.Thm_GlobalTheory_EtC_CupSpec_d_pv
-- name    : GlobalTheory.EtC.CupSpec.d_pv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:14.12157+00:00
-- url     : https://prove2.me/theorems/846ea593-9e0c-52c6-8134-69872213ba8d
-- title:
--   Cup Spec: d pv
-- statement:
--   The Cup Spec construction uses the d pv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L168-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L168-L176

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

theorem GlobalTheory.EtC.CupSpec.d_pv {n₁ m₁ : ℤ} (hn : n + 1 = n₁) (hm : m + 1 = m₁) (a : Cochain ((chains R).obj E) I n)
    (b : Cochain ((chains R).obj E) J m) (w w' : ℤ) (hw : w + 1 = w') (p r : ℕ) (y : Sx E p U) (z : Sx E r U)
    (h : (-(p : ℤ) + n) + (-(r : ℤ) + m) = w) :
    Sec.map (K.d w w') (pv μ a b w p r y z) =
      (pv μ (δ n n₁ a) b w' p r y z - sg n₁ • bdL (pv μ a b w') p r y z) +
        sg (-(p : ℤ) + n) • (pv μ a (δ m m₁ b) w' p r y z - sg m₁ • bdR (pv μ a b w') p r y z) := by sorry
