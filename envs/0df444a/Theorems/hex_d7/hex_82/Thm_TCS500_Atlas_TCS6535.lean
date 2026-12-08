-- Prove2me | Theorems.hex_d7.hex_82.Thm_TCS500_Atlas_TCS6535
-- name    : TCS500.Atlas.TCS6535
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:43.299737+00:00
-- url     : https://prove2.me/theorems/d782697c-23ee-59a2-9774-e936e355c62e
-- title:
--   Nonuniform \(\mathrm{TC}^{0}\) versus \(\mathrm{NC}^{1}\) (TCS-6535)
-- statement:
--   Is $\mathrm{TC}^{0}\subsetneq \mathrm{NC}^{1}$ for the nonuniform circuit classes defined below? Equivalently, does there exist a Boolean function family $f=(f_{n}:\{0,1\}^{n}\to \{0,1\})$ in $\mathrm{NC}^{1}$ such that for every fixed depth $d\ge 1$, exponent $k\ge 1$, and constant $M\ge 1$, there is an n for which every depth-at-most-d majority circuit computing $f_{n}$ exactly has size greater than $M(n+1)^{k}$?
--
--   Use a [Boolean circuit](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits) with $n$ input nodes, constants 0 and 1 available, and one designated output. Depth is the maximum number of gates on an input-to-output path. Size is the number of gates plus the number of wires; if an input is repeated at a gate, each occurrence counts as a wire. A majority circuit has AND and OR gates of arbitrary positive fan-in, NOT gates of fan-in one, and MAJ gates of arbitrary positive fan-in m, with output 1 exactly when strictly more than $m/2$ inputs equal one. An even tie gives zero. $\mathrm{TC}^{0}$ consists of all families with such circuits of size at most $M(n+1)^k$ and depth at most d for every n, for some constants M,k,d depending on the family. $\mathrm{NC}^{1}$ consists of families with circuits over AND, OR, NOT, with fan-in at most two (one for NOT), size at most $M(n+1)^k$, and depth at most $b \log _{2}(n+1)$, for fixed M,k,b. Circuits may share intermediate gates. Both classes are nonuniform: an arbitrary separate circuit may be chosen for each input length, without any requirement to compute its description. The output must be correct on every input; no randomness, approximation, promise, or distributional error is allowed.
--
--   Prove $\mathrm{TC}^{0}\subsetneq \mathrm{NC}^{1}$ or $\mathrm{TC}^{0}=\mathrm{NC}^{1}$ for the nonuniform families defined here. Strictness requires a single $\mathrm{NC}^{1}$ family with no polynomial-size constant-depth majority-circuit family; equality requires that every $\mathrm{NC}^{1}$ family admit such a family.
-- source:
--   TCS-6535, Nonuniform \(\mathrm{TC}^{0}\) versus \(\mathrm{NC}^{1}\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6535. Lijie Chen; Roei Tell Bootstrapping Results for Threshold Circuits “Just Beyond” Known Lower Bounds, ECCC TR18-199; STOC 2019; lower-bound implication for NC¹-complete Boolean formula evaluation, S_5 word problem and width-five connectivity https://eccc.weizmann.ac.il/report/2018/199/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS6535).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS6535 :
    AtlasA.TCS6535 := by sorry
