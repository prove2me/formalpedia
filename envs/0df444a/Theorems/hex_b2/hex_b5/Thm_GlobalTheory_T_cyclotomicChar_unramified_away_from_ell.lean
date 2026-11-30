-- Prove2me | Theorems.hex_b2.hex_b5.Thm_GlobalTheory_T_cyclotomicChar_unramified_away_from_ell
-- name    : GlobalTheory.T.cyclotomicChar_unramified_away_from_ell
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:16:05.861885+00:00
-- url     : https://prove2.me/theorems/b2b5fd39-f5df-5918-9704-f5d5768de2c4
-- title:
--   T: cyclotomic Char unramified away from ell
-- statement:
--   The T construction uses the cyclotomic Char unramified away from ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicCharUnramifiedAwayFromEllStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicCharUnramifiedAwayFromEllStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharUnramifiedAwayFromEll
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_d5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharUnramifiedAwayFromEllStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cyclotomicChar_unramified_away_from_ell : ∀ (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)), v ∉ placesOver D.host.E (D.nd.l i) → ∀ γ ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), epsU D.nd i γ = 1 ∧ ∀ c, 1 ≤ c → c ≤ D.R.t → chiU D.nd i c γ = chiU D.nd i 1 γ := by sorry
