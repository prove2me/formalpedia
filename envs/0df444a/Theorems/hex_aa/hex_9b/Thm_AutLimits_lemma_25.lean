-- Prove2me | Theorems.hex_aa.hex_9b.Thm_AutLimits_lemma_25
-- name    : AutLimits.lemma_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:50:52.698625+00:00
-- url     : https://prove2.me/theorems/aa9b84c5-1353-5708-8cab-5c9a2bb2ce6f
-- title:
--   Lemma 25 (p. 103) — Single-qubit D4 extension
-- statement:
--   **Lemma 25** (arXiv:2609.19250v1, p. 103). For every V ∈ PU(2) with V ∉ Cl°_1 and VZV† ≠ ±Z (T = diag(1, e^{iπ/4})), the topological closure of the subgroup ⟨X, S, V⟩ ≤ PU(2) is either PU(2) or T Cl°_1 T†.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - reading: ⟨X, S, V⟩ is either PU(2) or T Cl°₁ T† → the topological closure (in U(2), with all global phases adjoined) of the generated group is U(2) or the set of u with T† u T ∈ Cl°₁; reason: the overline is lost in the text layer; a finitely generated group is countable, so only its closure can be PU(2) (declared reading)
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Lemma 25, p. 103

import Mathlib
import Definitions.hex_82.hex_7a.Def_AutLimits_Unitary

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Lemma 25** (single-qubit `D₄` extension; arXiv:2609.19250v1, p. 103). Let `V ∈ PU(2)` and
`T = diag(1, e^{iπ/4})`. If `V ∉ Cl°₁` and `V Z V† ≠ ±Z`, then the closure of `⟨X, S, V⟩` is either
`PU(2)` or `T Cl°₁ T†`. (Statement in `U(2)` with all global phases adjoined: the closure of the
generated group is all of `U(2)` or the phase-closed set `T Cl°₁ T†`.) -/
theorem lemma_25 (V : Op1) (hV : V ∈ unitary Op1) (hcl : ¬ IsClifford1 V)
    (hZ : V * pZ * star V ≠ pZ ∧ V * pZ * star V ≠ -pZ) :
    genClosure {as1 pX, as1 gS, as1 V} = Set.univ ∨ genClosure {as1 pX, as1 gS, as1 V} = TCliffordT := by sorry

end AutLimits
