-- Prove2me | Theorems.hex_89.hex_9f.Thm_OAI_QAC_ancillaProjection_diagonal
-- name    : OAI.QAC.ancillaProjection_diagonal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T00:53:05.968488+00:00
-- url     : https://prove2.me/theorems/899f9e8b-e7d6-4246-82f4-4ca0499f6419
-- title:
--   The zero-ancilla projection is diagonal in the computational basis
-- statement:
--   Let $n,N\in\mathbb N$ (no relation between them is assumed). The ancilla projection on $N$ qubits is the tensor product
--
--   $$
--   \Pi_{\mathrm{anc}}=\bigotimes_{i=0}^{N-1}A_i,\qquad A_i=\begin{cases}I, & i<n,\\ |0\rangle\langle0|, & i\ge n,\end{cases}
--   $$
--
--   which leaves the first $n$ qubits untouched and projects every other qubit onto $|0\rangle$. The theorem states that, in the computational basis indexed by $\{0,1\}^N$, $\Pi_{\mathrm{anc}}$ is the diagonal matrix
--
--   $$
--   (\Pi_{\mathrm{anc}})_{z,w}=\begin{cases}1, & z=w\ \text{and}\ z_i=0\ \text{for every}\ i\ \text{with}\ n\le i\le N-1,\\ 0, & \text{otherwise}.\end{cases}
--   $$
--
--   In other words, $\Pi_{\mathrm{anc}}=\operatorname{diag}(\mathbf 1_V)$, where $V$ is the set of ancilla-valid words; when $n\ge N$ every word is ancilla-valid and $\Pi_{\mathrm{anc}}=I$.
--
--   This diagonal form makes products and traces involving $\Pi_{\mathrm{anc}}$ computable entrywise: the diagonal of $\Pi_{\mathrm{anc}}C$ is the diagonal of $C$ restricted to ancilla-valid words, which then become sums over padded inputs. This is how the initialization of the ancillas to $|0\rangle$ enters the trace form of the parity identity.
--
--   **Formalization Note** $\Pi_{\mathrm{anc}}$ is `ancillaProjection n N`, the factor $|0\rangle\langle0|$ is `rankOne (basisVector 0)`, and ancilla validity is the decidable predicate `ancillaValid n z`; the right side is `Matrix.diagonal` of the corresponding $0/1$ indicator.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/QuantumCircuit/Ancilla.lean#L62-L81

import Mathlib
import Definitions.hex_fb.hex_dd.Def_QACParity
import Definitions.hex_8d.hex_3d.Def_OAI_InformationTheory_QuantumCircuit_Basic
import Definitions.hex_fa.hex_63.Def_OAI_InformationTheory_QuantumCircuit_ProductProjection
import Definitions.hex_28.hex_a5.Def_OAI_InformationTheory_QuantumCircuit_Circuit
import Definitions.hex_8f.hex_43.Def_OAI_InformationTheory_QuantumCircuit_Count
import Definitions.hex_28.hex_aa.Def_OAI_InformationTheory_QuantumCircuit_Spectral
import Definitions.hex_35.hex_f2.Def_OAI_InformationTheory_QuantumCircuit_Transition
import Definitions.hex_8b.hex_32.Def_OAI_InformationTheory_QuantumCircuit_Reflection
import Definitions.hex_e4.hex_5b.Def_OAI_InformationTheory_QuantumCircuit_Polynomial
import Definitions.hex_22.hex_e1.Def_OAI_InformationTheory_QuantumCircuit_DepthZero
import Definitions.hex_b3.hex_d9.Def_OAI_InformationTheory_QuantumCircuit_Localization
import Definitions.hex_f0.hex_d7.Def_OAI_InformationTheory_QuantumCircuit_Toffoli
import Definitions.hex_79.hex_2a.Def_OAI_InformationTheory_QuantumCircuit_Physical
import Definitions.hex_28.hex_75.Def_OAI_InformationTheory_QuantumCircuit_Computational
import Definitions.hex_7c.hex_ae.Def_OAI_InformationTheory_QuantumCircuit_Ancilla

open OAI OAI.QAC
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Matrix Polynomial Filter Asymptotics

theorem OAI.QAC.ancillaProjection_diagonal (n N : ℕ) :
    ancillaProjection n N = Matrix.diagonal (fun z => if ancillaValid n z then 1 else 0) := by sorry
