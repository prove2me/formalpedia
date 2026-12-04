-- Prove2me | Theorems.hex_bf.hex_78.Thm_GlobalTheory_InertThetaCompare_good_of_unitary
-- name    : GlobalTheory.InertThetaCompare.good_of_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:17.669559+00:00
-- url     : https://prove2.me/theorems/bf782323-b9f0-5ff6-b7ed-495f4451e7f3
-- title:
--   Inert Theta Compare: good of unitary
-- statement:
--   The Inert Theta Compare construction uses the good of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L390-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L390-L419

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare
open IsDedekindDomain NumberField GlobalTheory.InertDoubleCoset GlobalTheory.SelfDualGenus
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  {σ : v.adicCompletion K →+* v.adicCompletion K} {n q : ℕ} {ϖ : v.adicCompletion K}

theorem GlobalTheory.InertThetaCompare.good_of_unitary (hU : IsUnramInv ϖ σ q) {π : v.adicCompletion K} (hπ : Valued.v π = WithZero.exp (-1 : ℤ))
    {d : List ℤ} (h1 : d.length = n) (h2 : d.Pairwise fun a b => b ≤ a) {g : GL (Fin n) (v.adicCompletion K)}
    (hg : g ∈ UJ σ (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K)))
    (hd : ∃ k₁ ∈ GLint (Fin n) (Ov K v), ∃ k₂ ∈ GLint (Fin n) (Ov K v),
      g.1 = k₁.1 * Matrix.diagonal (fun i : Fin n => π ^ d.getD i.1 0) * k₂.1) : Good n d := by sorry
