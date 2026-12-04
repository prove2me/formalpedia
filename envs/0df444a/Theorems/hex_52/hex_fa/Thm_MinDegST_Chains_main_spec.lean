-- Prove2me | Theorems.hex_52.hex_fa.Thm_MinDegST_Chains_main_spec
-- name    : MinDegST.Chains.main_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:10.991526+00:00
-- url     : https://prove2.me/theorems/52fa7de9-c5ea-56e0-b809-6c0a6bdf9b9e
-- title:
--   Specification of the driver program for the chain extraction
-- statement:
--   On the relocatable input (graph, $k$, forest), assume two subroutine calls that meet `CallSpec` and return molecules and regions forming a well-formed instance. Then the driver `main` outputs the molecules, the family of regions and the chain output, with a step bound equal to the two call bounds plus a linear term.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc MinDegST.L161 Function

theorem main_spec (C : Consts) {len3 len6 n k V : ℕ} {es fs : List (ℕ × ℕ)} {B3 B6 : ℕ}
    {Pm : List (ℕ × ℕ × ℕ) → Prop} {Qr : List (ℕ × ℕ × ℕ) → List (List ℕ) → Prop}
    {L B V1 V2 b1 b2 H : ℕ} (z : Sizes C n es.length fs.length L B V1 V2 b1 b2 H)
    (n1 : 1 ≤ n) (kn : k < n) (an : fs.length < n) (nm : n ≤ es.length + 1)
    (esl : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (fsl : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (s3 : CallSpec C.c3 len3 V1 (C.N1 * (n + 1)) ([n, k, thetaOf n fs.length, fs.length] ++ pairs fs) B3
      (fun out => ∃ ms, Pm ms ∧ out = Z (molsL ms)))
    (s6 : ∀ ms, Pm ms → CallSpec C.c6 len6 V2 (T2 C n es.length) (inp n k es fs ++ molsL ms) B6
      (fun out => ∃ rg, Qr ms rg ∧ out = Z (famEnc rg)))
    (hwf : ∀ ms rg, Pm ms → Qr ms rg → CWf ⟨n, k, es, fs, ms, rg⟩)
    (hV : bigV C n es.length k V1 V2 H ≤ V) {σ0 : Regs}
    (z0 : σ0 0 = (L : ℤ))
    (zi : ∀ i (h : i < (inp n k es fs).length), σ0 (i + 1) = (((inp n k es fs)[i] : ℕ) : ℤ))
    (zz : ∀ y, L < y → σ0 y = 0) :
    Runs V (main C) σ0 (fun t σ' =>
      t ≤ (4 * len3 + 48) * (B3 + 1) + (4 * len6 + 48) * (B6 + 1) +
        (5000 * (n + es.length) + C.w1 + C.w2 + C.e + 5000) ∧
      ∃ ms rg reg pc ent po T ord, Pm ms ∧ Qr ms rg ∧
        COut ⟨n, k, es, fs, ms, rg⟩ reg pc ent po T ord ∧
        ∃ out : List ℕ,
          out = molsL ms ++ famEnc rg ++ chainsOut ⟨n, k, es, fs, ms, rg⟩ reg ent T ord ∧
          σ' 0 = (out.length : ℤ) ∧ ∀ i (h : i < out.length), σ' (i + 1) = (out[i] : ℤ)) := by sorry

end MinDegST.Chains
