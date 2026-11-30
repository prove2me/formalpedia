-- Prove2me | Theorems.hex_8f.hex_3f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_hasFDerivAt_eval__a86f7ea82372
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_hasFDerivAt_eval__a86f7ea82372
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:52:56.787694+00:00
-- url     : https://prove2.me/theorems/8f3f8702-039e-4050-bb85-169b7cfca808
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AR Up SCo A has FDeriv At eval  a86f7ea82372: P2 M Reciprocity Theory Chart Restriction G AR Up SCo A has FDeriv At eval  a86f7ea82372
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AR Up SCo A has FDeriv At eval  a86f7ea82372 construction uses the P2 M Reciprocity Theory Chart Restriction G AR Up SCo A has FDeriv At eval  a86f7ea82372 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfA.lean#L54-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/SCoordStatementPfA.lean#L54-L73

import Mathlib
import Definitions.hex_60.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoA
open MvPolynomial
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} [Fintype ι]
  {K : Type*} [CommSemiring K] (σ : K →+* ℂ)

theorem P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_hasFDerivAt_eval__a86f7ea82372 (P : Polynomial (MvPolynomial ι K)) {h : V → ι → ℂ} {g : V → ℂ} {z0 : V}
    {Dh : ι → V →L[ℂ] ℂ} {Dg : V →L[ℂ] ℂ}
    (hh : ∀ i, HasFDerivAt (fun z => h z i) (Dh i) z0) (hg : HasFDerivAt g Dg z0) :
    HasFDerivAt (fun z => P.eval₂ (eval₂Hom σ (h z)) (g z))
      ((Polynomial.derivative P).eval₂ (eval₂Hom σ (h z0)) (g z0) • Dg +
        ∑ i, xTerm (eval₂Hom σ (h z0)) (g z0) i P • Dh i) z0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AR».«Up».«SCoA».«hasFDerivAt_eval₂» := P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_SCoA_hasFDerivAt_eval__a86f7ea82372
