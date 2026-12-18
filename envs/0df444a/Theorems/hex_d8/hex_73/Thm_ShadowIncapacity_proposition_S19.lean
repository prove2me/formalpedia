-- Prove2me | Theorems.hex_d8.hex_73.Thm_ShadowIncapacity_proposition_S19
-- name    : ShadowIncapacity.proposition_S19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:35.775338+00:00
-- url     : https://prove2.me/theorems/d8733fcf-1398-54ef-a858-10ee2a629a7e
-- title:
--   Proposition S19 — C^{⊗d} on the single-excitation code is the dephased erasure T⁽ᵈ⁾_{1/4,1/4}
-- statement:
--   For every $d\ge1$ and every state $\rho$ on $\mathbb C^d$, the output $C^{\otimes d}(W_d\rho W_d^\dagger)$ is supported on $\operatorname{span}\{|e_1\rangle,\dots,|e_d\rangle\}\oplus\operatorname{span}\{|vac\rangle\}$ (S117), and after identifying the first summand with $\mathbb C^d$ and $|vac\rangle$ with an erasure flag $|e\rangle$ it equals $T^{(d)}_{q,\eta}(\rho)=qZ_\eta(\rho)\oplus(1-q)\operatorname{Tr}(\rho)|e\rangle\langle e|$ (S118), with $q=\eta=1/4$, $Z_\eta=\eta\,\mathrm{id}+(1-\eta)\Delta$ (S119).
--
--   Differences from the source:
--   - encoding: the support claim (S117) and the induced channel (S118) on states supported on W_d ℂ^d → one identity C^{⊗d}(W_d ρ W_d†) = ι T⁽ᵈ⁾_{1/4,1/4}(ρ) ι† for every state ρ on ℂ^d, with ι the isometry |j⟩ ↦ |e_j⟩, |e⟩ ↦ |vac⟩; reason: the right side lies in the range of ι, which is (S117), and ι carries out the stated identification; states supported on W_d ℂ^d are exactly W_d ρ W_d†
--   - encoding: positions j = 1, …, d; ℂ^d ⊕ ℂ|e⟩ → positions Fin d (j ↦ j + 1); the index type Option (Fin d) with none the flag; reason: relabelling; same instances
-- source:
--   arXiv:2607.24693v3, Proposition S19, p. S22, PDF 31

import Mathlib
import Definitions.hex_1b.hex_bf.Def_ShadowIncapacity_Activation

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Proposition S19** (Exact dephased-erasure channel; arXiv:2607.24693v3, p. S22). For every
`d ≥ 1` and every state `ρ` on `C^d`, the output of `C^{⊗d}` on the encoded state `W_d ρ W_d†` lies in
`span{|e₁⟩, …, |e_d⟩} ⊕ span{|vac⟩}` (S117), and after identifying `|j⟩ ↔ |e_j⟩` and the erasure flag
`|e⟩ ↔ |vac⟩` it equals `T^{(d)}_{q,η}(ρ) = q Z_η(ρ) ⊕ (1 − q) Tr(ρ)|e⟩⟨e|` (S118) with
`q = η = 1/4`, `Z_η = η id + (1 − η)Δ` (S119). -/
theorem proposition_S19 (d : ℕ) (hd : 1 ≤ d) (ρ : Op (Fin d)) (hρ : IsDensity ρ) :
    tensorPow Cq d (Wd d * ρ * (Wd d)ᴴ) =
      flagEmb d * dephErasure d (1 / 4) (1 / 4) ρ * (flagEmb d)ᴴ := by sorry

end ShadowIncapacity
