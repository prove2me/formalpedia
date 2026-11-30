-- Prove2me | Theorems.hex_a0.hex_e2.Thm_GlobalTheory_CharpolyNewton_newton_fn
-- name    : GlobalTheory.CharpolyNewton.newton_fn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:01:32.114906+00:00
-- url     : https://prove2.me/theorems/a0e24b81-baad-45c8-8bd6-0a22b8d83814
-- title:
--   Charpoly Newton: newton fn
-- statement:
--   The Charpoly Newton construction uses the newton fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolyOfPowerTraces.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolyOfPowerTraces.lean#L13-L19

import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_2c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSemisimple
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_93.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfPowerTraces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.Cong GlobalTheory.PsChar
open GlobalTheory GlobalTheory.CharpolyNewton
open Polynomial Finset
variable {k : Type} [Field k]

theorem GlobalTheory.CharpolyNewton.newton_fn {σ : Type} [Fintype σ] (f : σ → k) (j : ℕ) :
    (j : k) * (univ.val.map f).esymm j = (-1) ^ (j + 1) *
      ∑ a ∈ antidiagonal j with a.1 < j,
        (-1) ^ a.1 * (univ.val.map f).esymm a.1 * ∑ i, f i ^ a.2 := by sorry
