-- Prove2me | Theorems.hex_9b.hex_ec.Thm_ssc_ham_sparsification_workflow
-- name    : ssc_ham_sparsification_workflow
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:42:51.88828+00:00
-- url     : https://prove2.me/theorems/9becf1e2-9794-5806-80bc-98d2b3b67e28
-- title:
--   Time and space of the directed sparsifier
-- statement:
--   A single program enumerates the sparse restrictions and invokes the supplied visitor with explicit transition costs and polynomial workspace.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1

import Definitions.hex_34.hex_01.Def_SscHamCheckRun
import Definitions.hex_10.hex_97.Def_SscHamStream
open Ssc Ssc.D1 Ssc.WordCode Ssc.TapeTask Ssc.HamStream

theorem ssc_ham_sparsification_workflow (V : TapeTask.Program) (v : ℕ) (alu : BinaryMagnitude.Sound) :
    ∃e,∀{m n l q B cost : ℕ} (src dst : Fin m→Fin n) (root : Fin n) (G : Finset (Fin m)) (env seed : List Bool)
      (f : FamilyFold.Update m) (valid : List Bool→Prop),
      2≤B → (HamMasks.context src dst G).length≤B → env.length≤B → m≤B → l≤B → q≤B →
      0<cost → valid seed → (∀a,valid a → a.length≤B) →
      (∀C∈parts src dst G l q,∀a,valid a → valid (f a C) ∧
        Executes V v B cost (threeWords env (SetMask.write C) a) (threeWords env (SetMask.write C) (f a C))) →
      let g := (small (family src dst G) l).card
      let cfg := config src dst G l q env
      let out := (parts src dst G l q).foldl f seed
      Executes (SparseFold.program (HamCheckRun.program alu) V alu) e B (g^2*2^costBits n m l+g*cost)
        (threeWords cfg (SetMask.write (∅:Finset (Fin m))) seed) (threeWords cfg [] out) ∧ valid out := by sorry
