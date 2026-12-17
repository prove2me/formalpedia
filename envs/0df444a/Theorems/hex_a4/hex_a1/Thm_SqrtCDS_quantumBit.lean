-- Prove2me | Theorems.hex_a4.hex_a1.Thm_SqrtCDS_quantumBit
-- name    : SqrtCDS.quantumBit
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:13.174487+00:00
-- url     : https://prove2.me/theorems/a4a18a21-702b-50a0-8152-9004576d9d7f
-- title:
--   Quantum disclosure of a bit for binary inner product requires $\Omega(\sqrt n)$ shared entropy and communication
-- statement:
--   Alice and Bob receive respective $n$-bit strings $x,y$ and may both know the secret bit. They share an arbitrary finite-dimensional state $\omega_{LR}$ independent of the inputs and secret. Each applies a local channel depending on the local input and bit. They send quantum registers $U,V$ to a referee who knows both inputs and has no share of the initial state.
--
--   On every pair with binary inner product one, the same decoder must recover either bit with probability at least $9/10$. On every pair with inner product zero, a single density matrix must be within trace distance $1/10$ of each of the two joint message states. Trace distance is half the trace norm. Both decoder and simulator may depend on the pair.
--
--   There are absolute constants $c>0$ and $n_0$ such that for every $n\ge n_0$ every such protocol satisfies both
--
--   $$
--   \min\{S(\omega_L),S(\omega_R)\}\ge c\sqrt n,\qquad
--   \log_2\dim U+\log_2\dim V\ge c\sqrt n.
--   $$
--
--   Here $S$ denotes von Neumann entropy in bits. Each bound holds without constraining the other resource.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L78-L98

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model

open QuantumCDS

theorem SqrtCDS.quantumBit : BitLowerBound := by sorry
