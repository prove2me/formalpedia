-- Prove2me | Theorems.hex_8e.hex_a4.Thm_SqrtCDS_theorem1
-- name    : SqrtCDS.theorem1
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:13.387697+00:00
-- url     : https://prove2.me/theorems/8ea4618a-bd6e-54ed-ab0e-2d7ab1292fac
-- title:
--   Square-root lower bounds for classical CDS, quantum CDS and $f$-routing
-- statement:
--   Let $f(x,y)=x\cdot y\bmod 2$ for two $n$-bit strings. The shared resource is independent of the inputs and the secret. All registers and alphabets are finite, with no bound on size. Decoders know both inputs. Let $C$ denote any one of the following costs, measured in bits or qubits.
--
--   * For classical CDS of a bit, take the Shannon entropy of the shared variable or the sum of the binary logarithms of the message alphabet sizes.
--   * For quantum CDS of a bit or qubit, take the smaller marginal entropy of the shared state or the sum of the binary logarithms of the message dimensions.
--   * For one-round $f$-routing of a qubit, take the entanglement of formation of the shared state. The simultaneous messages may have arbitrary length.
--
--   In bit disclosure, both senders may know the bit. On each one-input, the referee recovers each bit with error at most $0.1$. On each zero-input, one simulator works for both bits within $0.1$ in total variation or trace distance. For a qubit secret, Alice receives the input qubit. The decoded channel on ones and message channel on zeros must be within $0.1$ of the identity and a replacement channel, respectively, in unhalved diamond norm. In routing, Alice recovers the qubit on zeros and Bob on ones. The unhalved diamond error need only average at most $0.1$ over uniform input pairs.
--
--   For each choice of cost there exist absolute constants $c>0$ and $n_0$ such that every qualifying protocol satisfies
--
--   $$
--   C\ge c\sqrt n \qquad (n\ge n_0).
--   $$
--
--   Each disclosure bound holds even if the other resource is unlimited.
-- source:
--   Hexagon 2612.02818v1, §§1.1–1.2, pp. 1–2, Theorem 1 on p. 2. https://hexagonmath.org/2612.02818v1 · Lean source https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L116-L117

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model

theorem SqrtCDS.theorem1 : SqrtCDS.Theorem1 := by sorry
