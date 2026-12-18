-- Prove2me | Theorems.hex_7d.hex_06.Thm_LatticeLindbladSim_lemma_3_16
-- name    : LatticeLindbladSim.lemma_3_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:23.294638+00:00
-- url     : https://prove2.me/theorems/7d0609c4-dcf6-592f-aec0-32cf7f0c52f6
-- title:
--   Lemma 3.16 — matrix elements of the excitation-truncated collision unitary Π^{≤n_c} Û Π^{≤n_c}
-- statement:
--   In the setting of Section 3.5.2 ($n$ qudits, $K$ Hermitian terms $h_j$ with $\|h_j\|\le1$, jumps $\|L_j\|\le1$, groups $J_1,\dots,J_p$, $T_0\ge1$ steps of length $\delta>0$, $\hat U=\hat U_{T_0}\cdots\hat U_1$ of Eq. (70)) and for every cutoff $n_c\ge1$ (p. 18), $\Pi^{\le n_c}\hat U\Pi^{\le n_c}=\sum_{a,b\in B^{\le n_c}}(\sqrt\delta)^{|a\triangle b|}R^{(\delta)}_{a,b}\otimes|ex(a)\rangle\langle ex(b)|$, where $R^{(\delta)}_{a,b}=\prod_{\tau=T_0}^{1}\prod_je^{-i\delta h_j}R^{(\delta)}_{a(j,\tau),b(j,\tau)}(L_j)$ (Eq. (77), blocks of Lemma 3.11, factor order of $\hat U$) and $|ex(a)\rangle$ is the ancilla basis state $|a\rangle$.
--
--   Differences from the source:
--   - reading: R̃^(δ)_{a,b} in (75); 'R̃^(δ)_{a,b}(L) as defined in Lemma 3.11' in (77); upper limit T → R^(δ)_{a,b} of Eq. (77) (CollSetting.Rab) built from Lemma 3.11's blocks R^(δ)_{a,b}(L) (Rblk), product over τ = T₀, …, 1; reason: notation repair: the proof (Eq. (79)) uses R; Lemma 3.11 defines R without tilde; T is T₀
--   - reading: ∏_{j=1}^K in Eq. (70) and (77), order unspecified → inside one time step the factor j = 1 is applied first (rightmost), the same order in Û and in R_{a,b}; reason: the planner's declared reading, consistent with the sort order of p. 19 and Eq. (92)
--   - encoding: |ex(a)⟩ (excitation-location representation) → the ancilla computational basis state |a⟩; reason: ex is an injective re-encoding (Definition 3.14)
--   - generalization: Section 3.5.2 setting with O(1)-local h_j, L_j → no locality assumption on h_j, L_j (CollSetting.Admissible without Local); reason: the statement involves no constant depending on the locality and holds for all operators; with locality it is the source statement
-- source:
--   arXiv:2609.36203v1, Lemma 3.16, p. 19

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Definitions.hex_0b.hex_81.Def_LatticeLindbladSim_Compressed

set_option autoImplicit false

open Matrix
open scoped Matrix Kronecker

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- **Lemma 3.16** (arXiv:2609.36203v1, p. 19). In the setting of Section 3.5.2, for every cutoff `n_c ≥ 1` (p. 18),
`Π^{≤n_c} Û Π^{≤n_c} = ∑_{a,b ∈ B^{≤n_c}} (√δ)^{|a △ b|} R^(δ)_{a,b} ⊗ |ex(a)⟩⟨ex(b)|`, where
`R^(δ)_{a,b} = ∏_{τ=T₀}^{1} ∏_j e^{−iδh_j} R^(δ)_{a(j,τ),b(j,τ)}(L_j)` (Eq. (77), blocks of Lemma 3.11, same
factor order as `Û` in Eq. (70)) and `|ex(a)⟩` is the ancilla basis state `|a⟩`. -/
theorem lemma_3_16 (n d : ℕ) (C : CollSetting n d) (hC : C.Admissible) (nc : ℕ) (hnc : 1 ≤ nc) :
    C.projB nc * C.hatU * C.projB nc =
      ∑ a : C.Cfg, ∑ b : C.Cfg,
        if C.InB nc a ∧ C.InB nc b then
          ((Real.sqrt C.δ : ℂ) ^ C.symmDiffCard a b) • (C.Rab a b ⊗ₖ Matrix.single a b (1 : ℂ))
        else 0 := by sorry

end LatticeLindbladSim
