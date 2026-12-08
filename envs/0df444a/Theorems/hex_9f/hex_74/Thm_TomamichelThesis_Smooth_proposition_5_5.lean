-- Prove2me | Theorems.hex_9f.hex_74.Thm_TomamichelThesis_Smooth_proposition_5_5
-- name    : TomamichelThesis.Smooth.proposition_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:24:50.44749+00:00
-- url     : https://prove2.me/theorems/9f7454df-a053-5da3-9930-088f0cf3ed3d
-- title:
--   Proposition 5.5 — H^ε_min(A|B) ≤ H^ε′_max(A|B) + log 1/(1−(ε+ε′)²) for normalized states (corrected: Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\rho\in\mathcal S_=(\mathcal H_{AB})$ and $\varepsilon,\varepsilon'\ge0$ with $\varepsilon+\varepsilon'<1$. Then
--   $$H^\varepsilon_{\min}(A|B)_\rho\le H^{\varepsilon'}_{\max}(A|B)_\rho+\log\frac1{1-(\varepsilon+\varepsilon')^2}$$
--   (binary logarithm).
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of the chapter (e.g. Theorem 5.7, p. 79) uses this reading. Excludes nothing
--   - encoding: max / min over the compact $\varepsilon$-ball → real `sSup` / `sInf` of the image of the ball; reason: the ball is nonempty (it contains the state) and compact and the entropies are continuous and bounded on it under the stated hypotheses (Property i, p. 73), so the supremum and infimum are the attained maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces and operators on them; CPMs → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order), operator inequality $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`; a CPM as a finite Kraus family $E[X]=\sum_k E_kXE_k^\dagger$; reason: Lean convention; every CPM between finite-dimensional spaces has a Kraus representation (Lemma 2.3, p. 33) and conversely; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Proposition 5.5, p. 78

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
import Definitions.hex_a8.hex_ee.Def_TomamichelThesis_Smooth_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-- **Proposition 5.5**, arXiv:1203.2142v2, p. 78. Let `ρ ∈ S=(H_AB)` and `ε, ε′ ≥ 0` with
`ε + ε′ < 1`. Then `H^ε_min(A|B)_ρ ≤ H^{ε′}_max(A|B)_ρ + log (1 / (1 − (ε + ε′)²))`
(binary logarithm). -/
theorem proposition_5_5 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : TomamichelThesis.PurDist.IsNormalized ρ) (ε ε' : ℝ) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hsum : ε + ε' < 1) :
    smoothHmin ε ρ ≤ smoothHmax ε' ρ + Real.logb 2 (1 / (1 - (ε + ε') ^ 2)) := by sorry

end TomamichelThesis.Smooth
