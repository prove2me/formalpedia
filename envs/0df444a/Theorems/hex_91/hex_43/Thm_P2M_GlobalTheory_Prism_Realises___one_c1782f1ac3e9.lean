-- Prove2me | Theorems.hex_91.hex_43.Thm_P2M_GlobalTheory_Prism_Realises___one_c1782f1ac3e9
-- name    : P2M_GlobalTheory_Prism_Realises___one_c1782f1ac3e9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:12.85548+00:00
-- url     : https://prove2.me/theorems/9143310c-1209-5b90-9534-54968d2122d7
-- title:
--   P2 M Global Theory Prism Realises   one c1782f1ac3e9: P2 M Global Theory Prism Realises   one c1782f1ac3e9
-- statement:
--   The P2 M Global Theory Prism Realises   one c1782f1ac3e9 construction uses the P2 M Global Theory Prism Realises   one c1782f1ac3e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NormLeOneOfMemOL.lean#L474-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NormLeOneOfMemOL.lean#L474-L477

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

theorem P2M_GlobalTheory_Prism_Realises___one_c1782f1ac3e9 (H : Realises K E P e T ρ j) : ρ 1 = LinearMap.id := by sorry

alias «GlobalTheory».«Prism».«Realises».«ρ_one» := P2M_GlobalTheory_Prism_Realises___one_c1782f1ac3e9
