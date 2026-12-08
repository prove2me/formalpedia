-- Prove2me | Theorems.hex_5d.hex_7a.Thm_TomamichelThesis_Smooth_lemma_A_4
-- name    : TomamichelThesis.Smooth.lemma_A_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:24:43.362157+00:00
-- url     : https://prove2.me/theorems/5d7a3518-cd66-5086-a302-5ab0fb8fb720
-- title:
--   Lemma A.4 — H_max(XA|X′B)_ρ ≤ H_max(A|XX′B)_ρ for ρ coherent classical between X and X′ (corrected: coherent classical = supported on the range of Π_XX′)
-- statement:
--   Let $\rho\in\mathcal S_\le(\mathcal H_{XX'AB})$, where $\mathcal H_X\cong\mathcal H_{X'}$ carry the same basis $\{|x\rangle\}$, be coherent classical between $X$ and $X'$, that is, supported on the range of $\Pi_{XX'}=\sum_x|x\rangle\langle x|_X\otimes|x\rangle\langle x|_{X'}$: $\Pi_{XX'}\rho\Pi_{XX'}=\rho$. Then
--   $$H_{\max}(XA|X'B)_\rho\le H_{\max}(A|XX'B)_\rho.$$
--
--   Differences from the source:
--   - correction: 'coherent classical between X and X′' (p. 81: a state that commutes with $\Pi_{XX'}$) → `Π ρ Π = ρ` (support in the range of $\Pi_{XX'}$); reason: with mere commutation the lemma is false: for trivial $A$, $B$ and $\rho=\tfrac12(|0\rangle\langle0|+|1\rangle\langle1|)_X\otimes|0\rangle\langle0|_{X'}$ (diagonal, so it commutes with $\Pi_{XX'}$) one has $H_{\max}(X|X')_\rho=1>0\ge H_{\max}(A|XX')_\rho$ (DISPROOF.md). The proof (p. 155, PDF 161) uses $\|\sqrt\rho\sqrt{1\otimes\sigma}\|_1=\|\sqrt\rho\sqrt{\Pi(1\otimes\sigma)\Pi}\|_1$, which needs $\rho=\Pi\rho\Pi$; the coherent classical states the thesis uses are the purifications (5.5) and $\Pi\tau\Pi$ (Lemma A.3), all supported on the range of $\Pi$. Excludes the commuting states with weight outside the range of $\Pi$, for which the claim fails
--   - encoding: systems $X,X',A,B$ and the bipartitions $XA|X'B$, $A|XX'B$ → index `(x × a) × (x × b)` for $XA|X'B$; `moveX` regroups to `a × (x × (x × b))` for $A|XX'B$; reason: Lean convention; a reordering of tensor factors, same instances
--   - encoding: finite-dimensional Hilbert spaces and operators on them; CPMs → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order), operator inequality $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`; a CPM as a finite Kraus family $E[X]=\sum_k E_kXE_k^\dagger$; reason: Lean convention; every CPM between finite-dimensional spaces has a Kraus representation (Lemma 2.3, p. 33) and conversely; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Lemma A.4, p. 155

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
import Definitions.hex_a8.hex_ee.Def_TomamichelThesis_Smooth_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-- **Lemma A.4** (corrected: "coherent classical between X and X′" read as supported on the range
of `Π_{XX′}`, `Π ρ Π = ρ`), arXiv:1203.2142v2, p. 155. Let `ρ ∈ S≤(H_{XX′AB})` (grouped as
`(XA)(X′B)`) be coherent classical between `X` and `X′`. Then
`H_max(XA|X′B)_ρ ≤ H_max(A|XX′B)_ρ`. -/
theorem lemma_A_4 {x a b : Type} [Fintype x] [Fintype a] [Fintype b]
    [DecidableEq x] [DecidableEq a] [DecidableEq b]
    (ρ : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ)
    (hcc : coherentProj x a b * ρ * coherentProj x a b = ρ) :
    TomamichelThesis.MinMax.Hmax ρ ≤ TomamichelThesis.MinMax.Hmax (moveX ρ) := by sorry

end TomamichelThesis.Smooth
