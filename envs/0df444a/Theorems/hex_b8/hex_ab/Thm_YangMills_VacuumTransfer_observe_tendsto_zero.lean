-- Prove2me | Theorems.hex_b8.hex_ab.Thm_YangMills_VacuumTransfer_observe_tendsto_zero
-- name    : YangMills.VacuumTransfer.observe_tendsto_zero
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T01:58:15.380003+00:00
-- url     : https://prove2.me/theorems/b8abdbfe-4ff4-51a1-9b86-6e4bbb775ac3
-- title:
--   Vanishing of a vacuum-subtracted discrete observable
-- statement:
--   Under the same projected-transfer hypotheses, suppose additionally that $0\le r<1$ and $\|T(Qx)\|\le r\|Qx\|$ for every $x$. For each fixed vector $x$, the diagonal observable $C_x(n)=\langle Qx,V_n(Qx)\rangle$ satisfies
--
--   $$
--   C_x(n)\longrightarrow 0\qquad(n\to\infty).
--   $$
--
--   The convergence follows by squeezing $|C_x(n)|$ by the geometric bound $r^n\|Qx\|^2$. This is a consequence of a one-step contraction hypothesis, not a derivation of that hypothesis from physical reflection positivity.
-- source:
--   Original user-supplied auxiliary development for the Yang–Mills research program, final research archive dated 2026-12-15, SHA-256 0e4a839d1cb8c0a526403a4a9f090e1eac368666e4e8673ff288343ddcb65a72; work/LeanYangMills/Transfer.lean, declaration YangMills.VacuumTransfer.observe_tendsto_zero, lines 86–92. This is a scoped auxiliary result, not a statement from Jaffe–Witten and not a claim of the Clay theorem.

import Definitions.hex_fc.hex_fb.Def_YangMillsTransferCore_Defs
open scoped ComplexConjugate BigOperators
open Filter Topology
open YangMills
open YangMills.VacuumTransfer

theorem YangMills.VacuumTransfer.observe_tendsto_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : VacuumTransfer H) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hgap : ∀ x, ‖V.T (V.Q x)‖ ≤ r * ‖V.Q x‖) (x : H) :
    Tendsto (V.observe x) atTop (𝓝 0) := by sorry
