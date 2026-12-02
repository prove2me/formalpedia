-- Prove2me | Theorems.hex_6a.hex_24.Thm_LateralTheory_E_KillCokPf_Lem_finite_subcover
-- name    : LateralTheory.E.KillCokPf.Lem.finite_subcover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:40:15.742654+00:00
-- url     : https://prove2.me/theorems/6a246fa6-eba5-532f-af7b-7322d39966fb
-- title:
--   Lem: finite subcover
-- statement:
--   The Lem construction uses the finite subcover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling/FiniteSubcover.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling/FiniteSubcover.lean#L13-L22

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_33.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_FiniteSubcover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.KillCokPf LateralTheory.E.KillCokPf.Lem

theorem LateralTheory.E.KillCokPf.Lem.finite_subcover {D : CommRingCat.{0}} (D₁ : PrimeSpectrum D → CommRingCat.{0}) (e : ∀ r, D ⟶ D₁ r)
    (he : ∀ r, Et (e r)) (hr : ∀ r, r ∈ Set.range (PrimeSpectrum.comap (e r).hom)) :
    ∃ s : Finset (PrimeSpectrum D), ∀ x : PrimeSpectrum D, ∃ r ∈ s, x ∈ Set.range (PrimeSpectrum.comap (e r).hom) := by sorry
