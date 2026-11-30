-- Prove2me | Theorems.hex_7c.hex_7b.Thm_P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0
-- name    : P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:12.126814+00:00
-- url     : https://prove2.me/theorems/7c7bc6de-2dd7-52d9-92f1-8f6f045a05fd
-- title:
--   P2 M Global Theory Et C Cup Spec sub   val e555091f7cc0: P2 M Global Theory Et C Cup Spec sub   val e555091f7cc0
-- statement:
--   The P2 M Global Theory Et C Cup Spec sub   val e555091f7cc0 construction uses the P2 M Global Theory Et C Cup Spec sub   val e555091f7cc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L35-L38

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

theorem P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0 {N j l : ℕ} (h : j + l ≤ N) (i : Fin (N + 2)) (v : Fin (l + 1)) :
    (((SimplexCategory.subinterval j l h ≫ SimplexCategory.δ i).toOrderHom v : Fin (N + 2)) : ℕ) =
      if (v : ℕ) + j < i then (v : ℕ) + j else v + j + 1 := by sorry

alias «GlobalTheory».«EtC».«CupSpec».«sub_δ_val» := P2M_GlobalTheory_EtC_CupSpec_sub___val_e555091f7cc0
