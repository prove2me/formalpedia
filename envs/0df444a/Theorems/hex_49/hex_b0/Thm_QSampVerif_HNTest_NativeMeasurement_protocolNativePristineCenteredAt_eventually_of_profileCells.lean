-- Prove2me | Theorems.hex_49.hex_b0.Thm_QSampVerif_HNTest_NativeMeasurement_protocolNativePristineCenteredAt_eventually_of_profileCells
-- name    : QSampVerif.HNTest.NativeMeasurement.protocolNativePristineCenteredAt_eventually_of_profileCells
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-19T10:47:15.635745+00:00
-- url     : https://prove2.me/theorems/49b011be-21e2-5134-83f5-20f054fa8140
-- title:
--   Centered soundness from local attained profile bounds
-- statement:
--   Fix an efficient QFHE scheme, a fitted preparation front, the matching native source callbacks, a bounded-size reference question, and a polynomial adversarial size budget. If the admitted source cells obey their attained local profile estimates, then beyond a cutoff the pristine centered comparison holds for every adversarial prover within that budget.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristinePhysicalCentered.lean#L17-L69

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_36.hex_1a.Def_CVQC_GraphState_f4c7adbe14

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 13200
set_option cleanup.letToHave false

open QSampVerif QSampVerif.HNTest QSampVerif.HNTest.NativeMeasurement


open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeLabel.MarkedSourcePrepass RealCompilerLayout
open scoped Classical

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationFrontSetup
  protocolRosterPlansFromTape commonInput protocolScale TargetCircuit.encode

theorem QSampVerif.HNTest.NativeMeasurement.protocolNativePristineCenteredAt_eventually_of_profileCells
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hDecoded : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    (hFrontPPT : front.IsPPT) (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η) (budget : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → ∀ P : Prover, P.size ≤ budget.eval (lam+C.encode.length) →
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let d := 8*μ
    let pub := protocolPreparationPublicSetup lam C
    let K := pub.side*pub.side
    let compiled := compiledTargetCircuit lam C
    let err := 4*(16 : ℝ)^d*nativeFactorizableError (protocolPreparationJobs lam C).length
      (protocolNativeCheckedBitCap lam C) (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    (∀ (T : Finset (Fin K)), T.card < d → ∀ f majority pauli word,
      ProtocolNativePristineRankedAttainedProfileCellWitnesses (S := S) (b := b) front prior V suffix offset family
        lam C P reference compiled.outW.length T f majority pauli word compiled.outputDist err) →
    ProtocolNativePristineCenteredAt S b V suffix offset family lam C P reference := by sorry
