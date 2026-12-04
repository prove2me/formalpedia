-- Prove2me | Theorems.hex_d0.hex_fa.Thm_P2M_GlobalTheory_Prism_Realises___mul_b65d085c740c
-- name    : P2M_GlobalTheory_Prism_Realises___mul_b65d085c740c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:52.695022+00:00
-- url     : https://prove2.me/theorems/d0fa384f-e6c0-5a51-8b32-48fb1ab05fdb
-- title:
--   P2 M Global Theory Prism Realises   mul b65d085c740c: P2 M Global Theory Prism Realises   mul b65d085c740c
-- statement:
--   The P2 M Global Theory Prism Realises   mul b65d085c740c construction uses the P2 M Global Theory Prism Realises   mul b65d085c740c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NormLeOneOfMemOL.lean#L479-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NormLeOneOfMemOL.lean#L479-L485

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
open GlobalTheory.Prism.Realises
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
  {T : Type} [AddCommGroup T] [Module ℤ_[l] T] {ρ ρ' : ↥(GK K) → (T →ₗ[ℤ_[l]] T)}
  {j : E.M P →ₛₗ[(inclW l).comp e.toRingHom] (WCb l ⊗[ℤ_[l]] T)}

theorem P2M_GlobalTheory_Prism_Realises___mul_b65d085c740c (H : Realises K E P e T ρ j) (g h : ↥(GK K)) : ρ (g * h) = ρ g ∘ₗ ρ h := by sorry

alias «GlobalTheory».«Prism».«Realises».«ρ_mul» := P2M_GlobalTheory_Prism_Realises___mul_b65d085c740c
