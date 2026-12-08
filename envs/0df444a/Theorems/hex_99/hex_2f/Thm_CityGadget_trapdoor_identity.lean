-- Prove2me | Theorems.hex_99.hex_2f.Thm_CityGadget_trapdoor_identity
-- name    : CityGadget.trapdoor_identity
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:00.561232+00:00
-- url     : https://prove2.me/theorems/992f50e0-09f1-5c08-9611-1ae4f71dff10
-- title:
--   G-trapdoor identity $A\,[R;I]=HG$
-- statement:
--   Let $n,k,\bar m\in\mathbb{N}$, $q=2^k$, and let $G=I_n\otimes(1,2,\dots,2^{k-1})\in\mathbb{Z}_q^{n\times nk}$ be the gadget matrix, with columns indexed by pairs $(i,j)$, $i<n$, $j<k$. For $\bar A\in\mathbb{Z}_q^{n\times\bar m}$, an integer matrix $R\in\mathbb{Z}^{\bar m\times nk}$ and a tag $H\in\mathbb{Z}_q^{n\times n}$ put $A=[\,\bar A\mid HG-\bar AR\,]\in\mathbb{Z}_q^{n\times(\bar m+nk)}$ and $T=\begin{bmatrix}R\\ I\end{bmatrix}\in\mathbb{Z}^{(\bar m+nk)\times nk}$. Then
--
--   $$A\cdot T=H\cdot G\pmod q.$$
--
--   No hypothesis on $H$ or $R$ is needed. This identity is what makes $R$ a $G$-trapdoor for $A$: it transports the easy problems for $G$ to $A$.
--
--   **Formalization Note.** $T$ is an integer matrix (`trapT`), cast entrywise to $\mathbb{Z}_q$ by `castMat`.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked)

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-- **G-trapdoor identity** (cf. Micciancio–Peikert 2012, §4–5): for `A = [Ā | H·G − Ā·R]`,
`A · [R; I] = H · G`, for every `Ā`, integer `R` and tag `H`. -/
theorem trapdoor_identity {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H : Matrix (Fin n) (Fin n) (Zq k)) :
    trapA Abar R H * castMat k (trapT R) = H * G n k := by sorry

end CityGadget
