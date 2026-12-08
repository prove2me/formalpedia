-- Prove2me | Theorems.hex_d2.hex_0b.Thm_TCS500_Atlas_TCS0013
-- name    : TCS500.Atlas.TCS0013
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:06.316006+00:00
-- url     : https://prove2.me/theorems/d20b51a0-5515-58e8-b6e0-b6bf305960c9
-- title:
--   Efficient explicit constant-rate tree codes (TCS-0013)
-- statement:
--   Do there exist a fixed finite output alphabet $\Sigma$, constants $0<\delta<1$ and $0<\alpha<\delta/2$, and uniform deterministic polynomial-time encoding and decoding algorithms for binary tree codes of every height $N\ge1$, with relative tree distance at least $\delta$ and decoding from suffix error fraction at most $\alpha$? Both $|\Sigma|$ and the two positive distance parameters must be independent of $N$. The binary information rate $1/\log_2|\Sigma|$ is therefore a positive constant. The precise causal and decoding requirements are specified below.
--
--   Fix an integer $q=|\Sigma|\ge2$ and identify $\Sigma$ with $\{0,\ldots,q-1\}$, represented by fixed-length binary symbols. For each height $N$, an encoder defines maps $C_N:\{0,1\}^{\le N}\to\Sigma^{\le N}$ with $|C_N(x)|=|x|$, $C_N(\varepsilon)=\varepsilon$, and prefix consistency: if $u$ is a prefix of $x$, then $C_N(u)$ is the prefix of $C_N(x)$ of length $|u|$. Thus an output symbol cannot depend on future input bits. For every $N\ge1$, $1\le\ell\le N$, and distinct $x,y\in\{0,1\}^{\ell}$, let $j$ be the first input position where $x_j\ne y_j$. The tree-distance requirement is
--
--   $$
--   \bigl|\{t\in\{j,\ldots,\ell\}:C_N(x)_t\ne C_N(y)_t\}\bigr|\ \ge\ \delta(\ell-j+1).
--   $$
--
--    Divergence is defined using the input histories, even if some output labels coincide. For equal-length $u,v\in\Sigma^\ell$, $\ell\ge1$, define suffix distance
--
--   $$
--   d_{\mathrm{sfx}}(u,v)=\max_{1\le j\le\ell}\frac{|\{t\in\{j,\ldots,\ell\}:u_t\ne v_t\}|}{\ell-j+1}.
--   $$
--
--    A decoder receives $1^N$ and any $w\in\Sigma^\ell$, $1\le\ell\le N$, and returns a binary string of length $\ell$, or a failure symbol. For every $x\in\{0,1\}^\ell$, if $d_{\mathrm{sfx}}(w,C_N(x))\le\alpha$, the output must be exactly $x$. No correctness requirement is imposed outside this promise, but the decoder must still halt within its time bound. The promise bounds errors in every suffix of the received prefix. It is not a bound on total Hamming error alone, which would not separate paths that diverge close to their end. The encoder and decoder are two fixed finite deterministic Turing-machine programs, with constants $K,k$, each using at most $K(N+1)^k$ bit steps per invocation on valid inputs. Encoding receives $1^N$ and the currently available input prefix $x$, and outputs $C_N(x)$. The known horizon $N$ is allowed; the code families for distinct horizons need not agree. All preprocessing, symbol calculations and output writes count toward the time bound, and there is no separately supplied table, advice, random seed, oracle or graph of the exponentially large tree. Constants and programs are independent of $N$, $\ell$, $x$ and $w$.
--
--   Give a complete mathematically correct Lean-checked construction of the fixed alphabet, positive constants, uniform encoder and decoder, and proofs of prefix consistency, the distance inequality, the promised decoding guarantee and polynomial bit complexity; or give a complete Lean-checked proof that no such collection exists. An existence proof for labels without efficient encoding and decoding does not fulfill the target. A growing alphabet, vanishing distance or decoding guarantee for selected input histories alone is insufficient. A limitation of an additional property not required above does not refute the stated existence claim.
-- source:
--   TCS-0013, Efficient explicit constant-rate tree codes, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0013. Avi Wigderson Mathematics and Computation, draft of 27 March 2018, Open Problem 15.34 on printed page 206; preceding tree-code discussion on pages 204–205; locators refer to the archived March 2018 draft https://www.math.ias.edu/files/mathandcomp.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/RandomSAT.lean (TCS500.Full.D.explicitTreeCodes).

import Definitions.hex_68.hex_d0.Def_TCS500_D_Structures

theorem TCS500.Atlas.TCS0013 :
    TCS500.Full.D.explicitTreeCodes := by sorry
