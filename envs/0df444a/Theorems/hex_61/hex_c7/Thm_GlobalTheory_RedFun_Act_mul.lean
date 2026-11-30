-- Prove2me | Theorems.hex_61.hex_c7.Thm_GlobalTheory_RedFun_Act_mul
-- name    : GlobalTheory.RedFun.Act_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:33:54.886737+00:00
-- url     : https://prove2.me/theorems/61c7f169-9eef-5ced-bb94-f5faf168894f
-- title:
--   Red Fun: Act mul
-- statement:
--   The Red Fun construction uses the Act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeOfSpan.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeOfSpan.lean#L74-L79

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries
variable {k G : Type} [Field k] [Group G] {Rk : Type} [CommRing Rk] [Algebra k Rk]

theorem GlobalTheory.RedFun.Act_mul (a : G → (Rk →ₐ[k] Rk)) (ha : ∀ g h x, a (g * h) x = a g (a h x)) (A : Ob k G) (g h : G)
    (y : Rk ⊗[k] (Fin A.m → k)) : Act a A (g * h) y = Act a A g (Act a A h y) := by sorry
