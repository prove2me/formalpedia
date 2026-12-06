-- Prove2me | Theorems.hex_84.hex_0c.Thm_ssc_circuit_entry_value
-- name    : ssc_circuit_entry_value
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:35.614539+00:00
-- url     : https://prove2.me/theorems/840cca78-433c-512c-b142-aa2e4307655b
-- title:
--   Evaluate the Boolean vertex on its actual D.1 query encoding
-- statement:
--   At every positive precision the decoded and evaluated Boolean program returns the exact D.1 coefficient bit string for the requested vertex and incident arguments.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem A.1, encoded Boolean vertex evaluator, p. 18

import Definitions.hex_da.hex_f8.Def_SscNetworkReader

theorem ssc_circuit_entry_value {l r e : ℕ} (s p : ℕ) (G : Ssc.Network l r e) (v : Ssc.D1.Vertex (Ssc.D1.booleanLift s p G))
    (args : List Bool) (arity : args.length=(Ssc.D1.ports (Ssc.D1.booleanLift s p G) v).length) (hp : 0<p) :
    Ssc.D1.Reader.booleanVertex (Ssc.D1.query (Ssc.D1.booleanLift s p G) v args)=
      some (Ssc.D1.record (Ssc.D1.booleanLift s p G) (Ssc.D1.booleanEntry s p G v args)) := by sorry
