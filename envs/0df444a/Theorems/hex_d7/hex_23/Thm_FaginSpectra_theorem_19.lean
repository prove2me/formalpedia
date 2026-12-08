-- Prove2me | Theorems.hex_d7.hex_23.Thm_FaginSpectra_theorem_19
-- name    : FaginSpectra.theorem_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:29.127924+00:00
-- url     : https://prove2.me/theorems/d723fec5-54ce-5dc8-8b61-29451253a0a5
-- title:
--   Theorem 19: generalized spectra are closed under complement iff the complement of $\mathrm{Mod}_\omega\exists U\forall x\exists!y(Qxy\wedge Uy)$ is a $\{Q\}$-spectrum
-- statement:
--   Let $\mathrm A=\mathrm{Mod}_\omega\exists U\forall x\exists!y(Qxy\wedge Uy)$ ($Q$ binary, $U$ unary). The class of generalized spectra is closed under complement iff $\mathrm{Fin}(Q)\setminus\mathrm A$ is a $\{Q\}$-spectrum.
--
--   Differences from the source:
--   - encoding: A = Mod_ω ∃U∀x∃!y(Qxy ∧ Uy) → exactHitClass: the finite {Q}-structures with a subset U of the universe such that every x has exactly one y ∈ U with Qxy; reason: an expansion by the unary symbol U is a subset of the universe; the first-order condition is spelled out
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 19, p. 64 (PDF 23)

import Definitions.hex_ad.hex_45.Def_FaginSpectra_Hamilton

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 19 (p. 64, PDF 23). Let `A = Mod_ω ∃U∀x∃!y(Qxy ∧ Uy)`. The class of generalized
spectra is closed under complement iff the complement of the `{Q}`-spectrum `A` is a
`{Q}`-spectrum. -/
theorem theorem_19 : GenSpecClosedCompl ↔ IsSSpectrum exactHitClassᶜ := by sorry

end FaginSpectra
