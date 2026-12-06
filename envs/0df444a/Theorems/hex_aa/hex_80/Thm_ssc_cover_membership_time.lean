-- Prove2me | Theorems.hex_aa.hex_80.Thm_ssc_cover_membership_time
-- name    : ssc_cover_membership_time
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:31.075957+00:00
-- url     : https://prove2.me/theorems/aa80e1fd-4c6b-5256-a29f-a7a537aead69
-- title:
--   Time and space for canonical membership
-- statement:
--   For at most ell sets of size at most k, a deterministic one-tape machine decides canonicality in polynomial space and polynomial times two to the power of k times ell transitions.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.1, Claim 4.4

import Definitions.hex_39.hex_db.Def_SscCanonicalRun
import Definitions.hex_3f.hex_08.Def_SscWordRequest
open Ssc Ssc.D1 Ssc.TapeTask Ssc.WordCode Ssc.WordCode.WordFunction Ssc.WordCode.WordRecords
open Ssc.CoverQueryTask Ssc.CanonicalTask

theorem ssc_cover_membership_time :
    ∃q,∃M : Machine q,∃d,∀{n m : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m)) (k ell : ℕ),
      S.card≤ell → (∀j∈S,(sets j).card≤k) →
      let w := WordRequest.encode (context sets) (SetMask.write S)
      let N := w.length+2
      ∃t≤N^d*2^(k*ell),HaltsUsing M w
        (fun bits=>∃b : Bool,bits=[b] ∧ (b=true ↔ canonical sets S)) t (N^d) := by sorry
