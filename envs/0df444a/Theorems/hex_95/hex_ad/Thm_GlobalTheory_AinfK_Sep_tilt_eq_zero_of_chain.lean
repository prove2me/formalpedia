-- Prove2me | Theorems.hex_95.hex_ad.Thm_GlobalTheory_AinfK_Sep_tilt_eq_zero_of_chain
-- name    : GlobalTheory.AinfK.Sep.tilt_eq_zero_of_chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:59.9139+00:00
-- url     : https://prove2.me/theorems/95ada6bd-bee3-5d3e-ac08-3a6950050224
-- title:
--   Sep: tilt eq zero of chain
-- statement:
--   The Sep construction uses the tilt eq zero of chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusCompatibleThetaZero.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusCompatibleThetaZero.lean#L14-L32

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCompatibleThetaZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.AinfK GlobalTheory.AinfK.Sep

theorem GlobalTheory.AinfK.Sep.tilt_eq_zero_of_chain {l : ℕ} [hl : Fact l.Prime] (f : ℕ) (hf : 0 < f) (c : OC l) (hc : ¬ IsUnit c)
    (r : ℕ → OCb l) (hr : ∀ n, r n = r (n + 1) ^ (l ^ f)) (hd : ∀ n, c ∣ (r n).untilt) : r 0 = 0 := by sorry
