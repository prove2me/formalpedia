-- Prove2me | Theorems.hex_71.hex_80.Thm_PPSLattice_hybrid56_negligible_of_reply
-- name    : PPSLattice.hybrid56_negligible_of_reply
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:52:56.907512+00:00
-- url     : https://prove2.me/theorems/7180cadd-3944-52fb-a989-5f0c306e2f52
-- title:
--   PPS Hybrids 5 and 6 are indistinguishable given a finite challenge responder
-- statement:
--   If a single polynomial-time second-stage responder approximates the ideal response by a uniform negligible event error, the real and uniform LWE experiments produce negligibly different Boolean acceptance probabilities in the corresponding PPS middle hybrid.
-- source:
--   Constructive finite-tape realization of the adaptive PPS query loop in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_75.hex_0b.Def_PPSLattice_Hybrid56PPTAdapter
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
open QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic Polynomial PPSLattice
open scoped ENNReal

theorem PPSLattice.hybrid56_negligible_of_reply (P : Params) (c : ℕ) (hP : P.Valid c) (hLWE : LWEHardFor P)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (payload : Bool) (A : RestrictedDec.Adversary)
    (hA : A.Valid) (reply : Hybrid56Reply) (hPoly : Poly reply) (budget : ℕ[X])
    (ε : ℕ → ℝ≥0∞) (hFinite : ∀ lam, ε lam ≠ ⊤)
    (hNeg : NoisyOWMPC.Negligible (fun lam => (ε lam).toReal))
    (hReply : ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      ∀ (ab : Hybrid56Input P lam r), EventApprox
      ((AvgPHETH.uniformDist ((hybrid56Adapter A reply budget).p.eval lam)).map
        (fun w => reply ((encNat lam).drop 1,r.1,r.2,lwe56Wire (P.q lam (stage56Choice r)) ab,w)))
      (hybrid56IdealReply P K sC H F G payload A lam r ab) (ε lam)) :
    NoisyOWMPC.Negligible (fun lam =>
      |((ppsHybrid56LWE P K sC H F G payload A lam true) true).toReal -
        ((ppsHybrid56LWE P K sC H F G payload A lam false) true).toReal|) := by sorry
