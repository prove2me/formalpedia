-- Prove2me | Theorems.hex_a9.hex_75.Thm_P2M_GlobalTheory_EtC_SchCls_ev___sch_a6dc86ccf595
-- name    : P2M_GlobalTheory_EtC_SchCls_ev___sch_a6dc86ccf595
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:27.208943+00:00
-- url     : https://prove2.me/theorems/a975de5e-403a-5796-9689-8dfdf38f61f0
-- title:
--   P2 M Global Theory Et C Sch Cls ev   sch a6dc86ccf595: P2 M Global Theory Et C Sch Cls ev   sch a6dc86ccf595
-- statement:
--   The P2 M Global Theory Et C Sch Cls ev   sch a6dc86ccf595 construction uses the P2 M Global Theory Et C Sch Cls ev   sch a6dc86ccf595 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchClsCocycleSec.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchClsCocycleSec.lean#L42-L50

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_64.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SchCls
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_EtC_SchCls_ev___sch_a6dc86ccf595 {X : Scheme.{0}} {I : Cx R} {n k : ℤ} (hk : n + 1 = k)
    (α : Cochain ((chains R).obj (sch.obj X)) I n) (U : Scheme.{0}) (p : ℕ) (s t : ℤ)
    (hs : -((p + 1 : ℕ) : ℤ) + n = s) (ht : -((p + 1 : ℕ) : ℤ) + k = t) (x : Sx (sch.obj X) (p + 1) U) :
    ev (δ n k α) (p + 1) t ht U x = Sec.map (I.d s t) (ev α (p + 1) s hs U x) +
      (if Even p then 0 else k.negOnePow • ev α p t (by omega) U x) := by sorry

alias «GlobalTheory».«EtC».«SchCls».«ev_δ_sch» := P2M_GlobalTheory_EtC_SchCls_ev___sch_a6dc86ccf595
