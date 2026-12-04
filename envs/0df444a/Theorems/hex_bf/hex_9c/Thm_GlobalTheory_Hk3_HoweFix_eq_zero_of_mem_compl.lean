-- Prove2me | Theorems.hex_bf.hex_9c.Thm_GlobalTheory_Hk3_HoweFix_eq_zero_of_mem_compl
-- name    : GlobalTheory.Hk3.HoweFix.eq_zero_of_mem_compl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:30:43.318198+00:00
-- url     : https://prove2.me/theorems/bf9ce7b2-0a61-5d9e-8c0f-ac31b64175b3
-- title:
--   Howe Fix: eq zero of mem compl
-- statement:
--   The Howe Fix construction uses the eq zero of mem compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeisenbergTranslateFixedIntegralUnitary.lean#L65-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeisenbergTranslateFixedIntegralUnitary.lean#L65-L84

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_95.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependentStatement
import Definitions.hex_0f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergTranslateFixedIntegralUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweFix
open Formalism.UG GlobalTheory.Hk3.HoweDuality

theorem GlobalTheory.Hk3.HoweFix.eq_zero_of_mem_compl {ι M : Type} [AddCommGroup M] [Module ℂ M] {V : ι → Submodule ℂ M}
    (hV : iSupIndep V) (F : Finset ι) :
    ∀ w : M, w ∈ (⨆ i ∈ F, V i) → (∀ d, w ∈ ⨆ (j) (_ : j ≠ d), V j) → w = 0 := by sorry
