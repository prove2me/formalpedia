-- Prove2me | Theorems.hex_52.hex_e9.Thm_QCapNoEncoding_coherentInfo_data_processing
-- name    : QCapNoEncoding.coherentInfo_data_processing
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-09T19:34:01.689948+00:00
-- url     : https://prove2.me/theorems/52e90c55-1b9c-5189-b793-8462617804ec
-- title:
--   Data processing inequality for coherent information
-- statement:
--   Let $\mathcal{H}_a$, $\mathcal{H}_b$, and $\mathcal{H}_c$ be finite-dimensional Hilbert spaces, let $\rho$ be a density operator on $\mathcal{H}_a$, and let $\mathcal{E} : \mathcal{L}(\mathcal{H}_a) \to \mathcal{L}(\mathcal{H}_b)$ and $\mathcal{D} : \mathcal{L}(\mathcal{H}_b) \to \mathcal{L}(\mathcal{H}_c)$ be trace-preserving completely positive quantum channels. Then post-processing $\mathcal{E}$ by $\mathcal{D}$ cannot increase the coherent information:
--
--   $$I_c(\rho, \mathcal{D} \circ \mathcal{E}) \le I_c(\rho, \mathcal{E}),$$
--
--   where $I_c(\rho, \mathcal{N}) = S(\mathcal{N}(\rho)) - S\big((\mathrm{id}_R \otimes \mathcal{N})(|\Psi_\rho\rangle\langle\Psi_\rho|)\big)$ for a purification $|\Psi_\rho\rangle \in \mathcal{H}_R \otimes \mathcal{H}_a$ of $\rho$ and von Neumann entropy $S$ in bits.
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Section II, p. 8 (citing Schumacher--Nielsen 1996, arXiv:quant-ph/9604022)

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Quantum data processing inequality for coherent information (Schumacher--Nielsen 1996;
Barnum--Smolin--Terhal, Sec. II, p. 8): post-processing a quantum channel `E` by any
trace-preserving completely positive channel `D` cannot increase coherent information,
`I(ρ, D ∘ E) ≤ I(ρ, E)`. -/
theorem coherentInfo_data_processing {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (ρ : Matrix a a ℂ) (hρ : IsDensity ρ)
    (E : Op a b) (hE : IsChannel E) (D : Op b c) (hD : IsChannel D) :
    coherentInfo ρ (D ∘ E) ≤ coherentInfo ρ E := by sorry

end QCapNoEncoding
