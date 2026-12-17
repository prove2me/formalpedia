-- Prove2me | Theorems.hex_7e.hex_cf.Thm_SqrtCDS_quantumQubit
-- name    : SqrtCDS.quantumQubit
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:20:32.515893+00:00
-- url     : https://prove2.me/theorems/7ecfa3ad-dd73-5403-9f7b-c09adf4db72e
-- title:
--   Quantum disclosure of a qubit for binary inner product requires $\Omega(\sqrt n)$ shared entropy and communication
-- statement:
--   Alice and Bob receive respective $n$-bit strings $x,y$ and share an input-independent finite-dimensional state $\omega_{LR}$, possibly mixed. Alice also receives an unknown qubit $Q$. They apply local channels from $QL$ to $U$ and from $R$ to $V$, depending on their respective strings. A referee knows both strings and receives only $U,V$.
--
--   For every pair with binary inner product one, there is a decoder from $UV$ to a qubit for which the recovered channel is within $1/10$ of the identity. For every zero pair, the joint message channel is within $1/10$ of a channel replacing the secret by a fixed state on $UV$. The decoder and replacement state can depend on the input pair. Both errors use the unhalved diamond norm, testing the full trace norm on arbitrary mixed inputs with any finite reference.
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
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L100-L106

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model

open QuantumCDS

theorem SqrtCDS.quantumQubit : QubitLowerBound := by sorry
