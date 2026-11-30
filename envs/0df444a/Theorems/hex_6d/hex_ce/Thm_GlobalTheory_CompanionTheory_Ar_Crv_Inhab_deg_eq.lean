-- Prove2me | Theorems.hex_6d.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_deg_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.Inhab.deg_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:59:29.999052+00:00
-- url     : https://prove2.me/theorems/6dced414-5241-5778-8e36-fd93a7506656
-- title:
--   Inhab: deg eq
-- statement:
--   The Inhab construction uses the deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L377-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsSplitGaussChars.lean#L377-L385

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.CompanionTheory.Ar.Crv.Inhab.deg_eq [FiniteDimensional K V]
    {L : C.I → AddSubgroup V} (b : C.I → Module.Basis (Fin (Module.finrank K V)) K V)
    (h : ∀ i, IsLatOf C i (b i) (L i)) :
    deg C L = ∑ᶠ i, (C.w i : ℤ) * WithZero.log (C.v i ((Module.finBasis K V).det (b i))) := by sorry
