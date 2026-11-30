-- Prove2me | Theorems.hex_cf.hex_fa.Thm_P2M_GlobalTheory_EtC_CupSpec_ev___succ_a37ea269c83a
-- name    : P2M_GlobalTheory_EtC_CupSpec_ev___succ_a37ea269c83a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:03.723326+00:00
-- url     : https://prove2.me/theorems/cffadfd9-485a-5ac2-a2fb-9608ade94cf8
-- title:
--   P2 M Global Theory Et C Cup Spec ev   succ a37ea269c83a: P2 M Global Theory Et C Cup Spec ev   succ a37ea269c83a
-- statement:
--   The P2 M Global Theory Et C Cup Spec ev   succ a37ea269c83a construction uses the P2 M Global Theory Et C Cup Spec ev   succ a37ea269c83a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroChains.lean#L151-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroChains.lean#L151-L164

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

theorem P2M_GlobalTheory_EtC_CupSpec_ev___succ_a37ea269c83a {m : ℤ} (hm : n + 1 = m) (α : Cochain ((chains R).obj E) I n) (U : Scheme.{0}) (p : ℕ) (s t : ℤ)
    (hs : -((p + 1 : ℕ) : ℤ) + n = s) (ht : -((p + 1 : ℕ) : ℤ) + m = t) (x : Sx E (p + 1) U) :
    ev (δ n m α) (p + 1) t ht U x = Sec.map (I.d s t) (ev α (p + 1) s hs U x) +
      m.negOnePow • ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • ev α p t (by omega) U (x.face i) := by sorry

alias «GlobalTheory».«EtC».«CupSpec».«ev_δ_succ» := P2M_GlobalTheory_EtC_CupSpec_ev___succ_a37ea269c83a
