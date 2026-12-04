-- Prove2me | Theorems.hex_62.hex_9d.Thm_GlobalTheory_IoInj_idem_ne_zero
-- name    : GlobalTheory.IoInj.idem_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:59:06.574903+00:00
-- url     : https://prove2.me/theorems/629dbe62-b616-5b76-8b7e-7cf49d18585d
-- title:
--   Io Inj: idem ne zero
-- statement:
--   The Io Inj construction uses the idem ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L323-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L323-L337

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IoInj
open PowerSeries
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL

theorem GlobalTheory.IoInj.idem_ne_zero {O E W : Type} [CommRing O] [CommRing E] [CommRing W] [Nontrivial W] {n : ℕ} [NeZero n]
    (j : LetA O n →+* E) (f : E →+* W) (φ₀ : O⟦X⟧ →ₐ[O] O⟦X⟧) (φE : E → E) (φW : W → W) (h0 : φW 0 = 0)
    (h₁ : ∀ a, φE (j a) = j (letφ φ₀ a)) (h₂ : ∀ e, f (φE e) = φW (f e)) (i : ZMod n) :
    f (j (Pi.single i 1)) ≠ 0 := by sorry
