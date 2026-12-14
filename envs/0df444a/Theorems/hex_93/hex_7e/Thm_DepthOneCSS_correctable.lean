-- Prove2me | Theorems.hex_93.hex_7e.Thm_DepthOneCSS_correctable
-- name    : DepthOneCSS.correctable
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:09.300485+00:00
-- url     : https://prove2.me/theorems/937e8bf4-5ac5-54c4-a934-ddca52e3879d
-- title:
--   Correctability and partition distance — arbitrary faults on any $s$ parts are correctable iff $d_{\mathrm{part}}\ge 2s+1$; $t_{\mathrm{part}}=\lfloor(d_{\mathrm{part}}-1)/2\rfloor$
-- statement:
--   For a positive CSS code $C$ and a partition $B$ of its qubits, and every $s\ge0$: the set of all operators supported on the union of at most $s$ parts satisfies the Knill–Laflamme conditions on the code space if and only if $d_{\mathrm{part}}(C;B)\ge 2s+1$. When $d_{\mathrm{part}}$ is finite, the largest such $s$ is $t_{\mathrm{part}}=\lfloor(d_{\mathrm{part}}-1)/2\rfloor$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: a partition B of the qubits → a part-label function B : qubits → β (parts = fibres); reason: every partition is the fibre partition of its label map
--   - reading: arbitrary faults on s parts are (always) correctable → the Knill–Laflamme conditions P E†F P = c_{E,F} P hold for all operators E, F supported on the union of at most s parts (written with matrix elements between code vectors); reason: the quantum error-correction conditions the paper invokes (Appendix A 4)
--   - reading: 'the largest such s is t_part' → for finite d_part = d, IsGreatest {s | correctable} ((d − 1)/2) (natural-number division); reason: when d_part = ∞ (no logical qubits) every s is correctable and there is no largest s
-- source:
--   arXiv:2610.06730v1, Correctability and partition distance (Section IV C, PDF 7), p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Correctability and partition distance (Sec. IV C, p. 7; Appendix A 4, pp. 15-16). For a CSS
code and a partition `B` of its qubits (gate supports of a layer and idle singletons), arbitrary
faults on any `s` parts (arbitrary errors supported on the union of at most `s` parts) are always
correctable — the Knill–Laflamme conditions hold for this error set — exactly when
`d_part(Q; B) ≥ 2s + 1`; the largest such `s` is `t_part = ⌊(d_part − 1)/2⌋`. -/
theorem correctable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) (hC : C.IsValid)
    {β : Type*} [DecidableEq β] (B : ι → β) :
    (∀ s : ℕ, KLCorrectable C (errorsOnParts B s) ↔ ((2 * s + 1 : ℕ) : ℕ∞) ≤ C.partDist B) ∧
    (∀ d : ℕ, C.partDist B = d →
      IsGreatest {s : ℕ | KLCorrectable C (errorsOnParts B s)} ((d - 1) / 2)) := by sorry

end DepthOneCSS
