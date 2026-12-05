-- Prove2me | Theorems.hex_5c.hex_ef.Thm_WeilConjectures_Etale_isLocalization_fractionRing_of_isIntegral_away
-- name    : WeilConjectures.Etale.isLocalization_fractionRing_of_isIntegral_away
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:37.882463+00:00
-- url     : https://prove2.me/theorems/5cef48ec-26fb-51df-b780-e4e72a03bd5c
-- title:
--   The fraction field of an integral extension of a localization at a discrete valuation
-- statement:
--   Let $C$ be a domain, $\pi\in C$, $E$ a domain integral over $C[1/\pi]$ (injectively), $L=\operatorname{Frac}E$, and $\mathfrak p$ a prime of $C$ with $C_{\mathfrak p}$ a discrete valuation ring with uniformizer $\pi$. Then $L$ is the localization of $E$ at $C\setminus\mathfrak p$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.20 (tag 00GT), p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isLocalization_fractionRing_of_isIntegral_away
    {C Cπ E L : Type*} [CommRing C] [IsDomain C] (π : C) [CommRing Cπ] [Algebra C Cπ]
    [IsLocalization.Away π Cπ] [CommRing E] [IsDomain E] [Algebra C E] [Algebra Cπ E]
    [IsScalarTower C Cπ E] [Algebra.IsIntegral Cπ E]
    (hinj : Function.Injective (algebraMap Cπ E)) [Field L] [Algebra E L] [IsFractionRing E L]
    (𝔭 : Ideal C) [𝔭.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime 𝔭)]
    (hπ : Irreducible (algebraMap C (Localization.AtPrime 𝔭) π)) :
    IsLocalization (Algebra.algebraMapSubmonoid E 𝔭.primeCompl) L := by sorry
