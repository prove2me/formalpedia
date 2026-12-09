-- Prove2me | Theorems.hex_d3.hex_a6.Thm_PPSLattice_ReactiveTape_nativeStep_correct
-- name    : PPSLattice.ReactiveTape.nativeStep_correct
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:51:24.036624+00:00
-- url     : https://prove2.me/theorems/d3a62054-1dc1-5824-ac2f-9481917e6ab9
-- title:
--   Polynomial-time PPS transition with exact control flow and bounded sampler error
-- statement:
--   With polynomial-time primitive programs, the one-step program is polynomial time. Independent ciphertext and key sampler error bounds transfer unchanged to the one-step PPS law when the encoded response fits the frame cap.
-- source:
--   Constructive finite-tape realization of the adaptive PPS query loop in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_b6.hex_8a.Def_PPSLattice_NativeReactivePPS
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
open QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic PPSLattice PPSLattice.ReactiveTape
open scoped ENNReal

theorem PPSLattice.ReactiveTape.nativeStep_correct (A : RestrictedDec.Adversary) (e : NativeEnc) (k : NativeKey) (j : NativeReject)
    (hA : Poly A.f) (he : Poly e) (hk : Poly k) (hj : Poly j) :
    Poly (nativeStep A e k j) ∧ ∀ (E : PPS)
    (clock aux cap ctx crs msk : Str) (N istar rem : ℕ) (payload : Bool)
    (state input : Str) (ε : ℝ≥0∞)
    (hEmpty : ∀ t, t.length ≤ A.p.eval clock.length → (ppsFrame rem t []).length ≤ cap.length)
    (hCap : ∀ t i mu v, t.length ≤ A.p.eval clock.length →
      (ppsFrame rem t (e (ctx,i,mu,v))).length ≤ cap.length)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (E.skEnc clock.length N crs msk i mu) ε)
    (hKey : ∀ raw, decSet raw ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ decSet raw) ∨ (payload = false ∧ istar ∈ decSet raw)) →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (E.kgen clock.length N crs msk (decSet raw)) ε), let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    EventApprox (compiledStepLaw (nativeStep A e k j) cfg (ppsFrame (rem+1) state input))
      ((abortStep E A clock.length N crs msk istar payload (fun ct => j (ctx,ct)) rem state input).map
        (encodeOutcome rem)) ε := by sorry
