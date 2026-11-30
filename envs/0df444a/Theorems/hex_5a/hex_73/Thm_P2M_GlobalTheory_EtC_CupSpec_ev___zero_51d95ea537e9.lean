-- Prove2me | Theorems.hex_5a.hex_73.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9
-- name    : P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:03.965495+00:00
-- url     : https://prove2.me/theorems/5a73e95a-db42-5343-b9fb-fe713e2eb63f
-- title:
--   P2 M Global Theory Et C Cup Spec ev   zero 51d95ea537e9: P2 M Global Theory Et C Cup Spec ev   zero 51d95ea537e9
-- statement:
--   The P2 M Global Theory Et C Cup Spec ev   zero 51d95ea537e9 construction uses the P2 M Global Theory Et C Cup Spec ev   zero 51d95ea537e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroChains.lean#L144-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroChains.lean#L144-L149

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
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
variable {E : Spc} {I : Cx R} {n : ℤ}

theorem P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9 {m : ℤ} (hm : n + 1 = m) (α : Cochain ((chains R).obj E) I n) (U : Scheme.{0}) (s t : ℤ)
    (hs : -((0 : ℕ) : ℤ) + n = s) (ht : -((0 : ℕ) : ℤ) + m = t) (x : Sx E 0 U) :
    ev (δ n m α) 0 t ht U x = Sec.map (I.d s t) (ev α 0 s hs U x) := by sorry

alias «GlobalTheory».«EtC».«CupSpec».«ev_δ_zero» := P2M_GlobalTheory_EtC_CupSpec_ev___zero_51d95ea537e9
