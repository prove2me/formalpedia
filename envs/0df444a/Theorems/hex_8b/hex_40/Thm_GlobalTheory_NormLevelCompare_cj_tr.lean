-- Prove2me | Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
-- name    : GlobalTheory.NormLevelCompare.cj_tr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:09.6996+00:00
-- url     : https://prove2.me/theorems/8b401d0d-2b95-5d8a-9970-fb80e7773fc0
-- title:
--   Norm Level Compare: cj tr
-- statement:
--   The Norm Level Compare construction uses the cj tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L162-L164

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {A A' : Type} [CommRing A] [Algebra ℚ A] [CommRing A'] [Algebra ℚ A'] (e : A ≃ₐ[ℚ] A')
variable {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']

theorem GlobalTheory.NormLevelCompare.cj_tr (g : A ⊗[ℚ] V ≃ₗ[A] A ⊗[ℚ] V) (x : A ⊗[ℚ] V) :
    cj e V g (tr e V x) = tr e V (g x) := by sorry
