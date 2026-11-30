-- Prove2me | Theorems.hex_85.hex_3c.Thm_GlobalTheory_HWL_Cmp_actS_tmul
-- name    : GlobalTheory.HWL.Cmp.actS_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:02:21.707326+00:00
-- url     : https://prove2.me/theorems/853c719d-9eee-4113-be69-d21b77bf5fe8
-- title:
--   Cmp: act S tmul
-- statement:
--   The Cmp construction uses the act S tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodDiscExtensionTateElement.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodDiscExtensionTateElement.lean#L35-L37

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {Qp LL : Type} [Field Qp] [Field LL] [Algebra Qp LL] (V : Type) [AddCommGroup V] [Module LL V]
  [Module Qp V] [IsScalarTower Qp LL V] (B : Type) [CommRing B] [Algebra Qp B]
variable {V B}
open TensorProduct
variable {Qp LL : Type} [Field Qp] [Field LL] [Algebra Qp LL] (V : Type) [AddCommGroup V] [Module LL V]
  [Module Qp V] [IsScalarTower Qp LL V] (B : Type) [CommRing B] [Algebra Qp B]
variable {V B}

theorem GlobalTheory.HWL.Cmp.actS_tmul (c : LL) (b : B) (x : V) (y : B) :
    _root_.GlobalTheory.HWL.Cmp.actS V B (c ⊗ₜ[Qp] b) (x ⊗ₜ[Qp] y) = (c • x) ⊗ₜ[Qp] (b * y) := by sorry
