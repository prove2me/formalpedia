-- Prove2me | Theorems.hex_d1.hex_9f.Thm_TCS500_Atlas_TCS5013
-- name    : TCS500.Atlas.TCS5013
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:06.76894+00:00
-- url     : https://prove2.me/theorems/d19f78a6-232c-556a-ae16-655ff2034458
-- title:
--   Sublinear communication for perfectly secure two-party computation (TCS-5013)
-- statement:
--   Is there a uniform two-party protocol in the trusted correlated-randomness model that perfectly computes every Boolean circuit $C:\{0,1\}^n\times\{0,1\}^n\to\{0,1\}$ with polynomial setup and computation, and online communication $O(n+g(s))$ for some function $g(s)=o(s)$, where $s$ is the circuit's supplied size? More precisely, seek fixed algorithms, constants $K,q\ge1$, and $g:\mathbb N_{\ge1}\to\mathbb R_{\ge1}$ with $\lim_{s\to\infty}g(s)/s=0$, such that every circuit and every pair of inputs satisfy the correctness and privacy conditions below; dealer computation, total setup length and both parties' computation are at most $K(n+s+1)^q$, while at most $K(n+g(s))$ bits are exchanged online. The circuit is arbitrary, without a layering or depth restriction. The additive input-length term fixes the source's sublinearity question in a form that also covers circuits of linear size.
--
--   A circuit is an explicitly given finite directed acyclic graph with $2n$ input vertices, Boolean constants, fan-in-two AND/OR gates, NOT gates, and one designated output. Fan-out is unrestricted. Let $s$ count all vertices, including inputs and constants; in particular $s\ge2n$. Gates and predecessors are encoded in topological order with binary indices. Both parties and the dealer know this public description. The inputs $x_0,x_1\in\{0,1\}^n$ are private to their respective parties. The size in the bound is that of the supplied circuit; the protocol may optimize its computation, but cannot charge an artificially padded circuit to increase its communication allowance.
--
--   Before the parties receive their inputs, a trusted randomized dealer, given only $C$, samples finite correlated strings $(r_0,r_1)$ and privately sends $r_b$ to party $b$. These strings may depend on $C$ but not on either input. The dealer then takes no further part. Dealer randomness consists of independent fair bits; its computation and output length obey the polynomial bound on every run. Independent local random tapes can be included in these strings. After this phase the parties are deterministic machines on their input, setup string and message history. Their descriptions are fixed across all circuits and lengths, and their complete online runtimes obey the same polynomial bound. There is no other setup, oracle or computational hardness assumption.
--
--   The parties exchange binary messages and output private bits $y_0,y_1$. Perfect correctness means
--
--
--   $$
--   \Pr[y_0\mathbin\oplus y_1=C(x_0,x_1)]=1
--   $$
--
--
--   for every input pair, where $\oplus$ is addition modulo two. The task uses the source's shared-output convention: neither party is required to learn the reconstructed answer. Perfect privacy against one passive corruption means that, for each $b$ and each fixed $C,x_b$, the distribution of party $b$'s entire view is identical for every choice of the other party's input. Its view includes $r_b$, all sent and received messages and its output. A passive adversary follows the protocol and may inspect that entire view with unlimited computation; the parties do not collude. Privacy and correctness have zero error.
--
--   Online cost is the worst-case number of bits sent in both directions, over inputs and all dealer outcomes of positive probability. Message boundaries, control information and input-dependent stopping must be encoded in this communication; timing and silence are not free channels. There is no separate round bound beyond polynomial runtime. The dealer's private deliveries are excluded from online communication but included in the setup-length bound. For every family whose circuit size is polynomial in $n$, the stated $\operatorname{poly}(n+s)$ resource bound is polynomial in the input length, as required by the source. A single choice of algorithms, $K,q,g$ must work for all such families, not only a fixed function or depth.
--
--   Give a complete mathematically correct Lean-checked proof of existence, including perfect privacy, correctness, polynomial setup/computation and a uniform sublinear $g$, or prove that no such protocol and resource bounds exist. A protocol for layered circuits only, a computationally secure construction, or a truth-table protocol using setup exponential in $n$ does not settle this target. A negative answer must rule out all sublinear savings allowed above, rather than only exactly optimal or one-round online communication.
-- source:
--   TCS-5013, Sublinear communication for perfectly secure two-party computation, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5013. Keitaro Hiwatashi; Koji Nuida Exponential Correlated Randomness Is Necessary in Communication-Optimal Perfectly Secure Two-Party Computation, Introduction and footnote 1 pose sublinear online communication with polynomial computation/setup; Definitions 1–2 specify perfect shared-output privacy and the stronger communication-optimal restrictions used in the lower bounds. https://doi.org/10.4230/LIPIcs.ITC.2023.18. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ProtocolExtensions.lean (Atlas500.B.ProtocolExtensions.tcs5013).

import Definitions.hex_db.hex_52.Def_TCS500_B_Interactive

theorem TCS500.Atlas.TCS5013 :
    Atlas500.B.ProtocolExtensions.tcs5013 := by sorry
