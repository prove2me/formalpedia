-- Prove2me | Theorems.hex_b1.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Crv_DegEquiv_isLatOf_tr
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv.isLatOf_tr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:18.471131+00:00
-- url     : https://prove2.me/theorems/b1e04f4f-2934-5237-9665-565c1bb9848a
-- title:
--   Deg Equiv: is Lat Of tr
-- statement:
--   The Deg Equiv construction uses the is Lat Of tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DegreeInvariantLinearEquiv.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DegreeInvariantLinearEquiv.lean#L18-L26

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_0f.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeInvariantLinearEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv
open GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
  {V' : Type} [AddCommGroup V'] [Module K V']

theorem GlobalTheory.CompanionTheory.Ar.Crv.DegEquiv.isLatOf_tr (e : V ≃ₗ[K] V') {i : C.I} {b : Module.Basis (Fin (Module.finrank K V)) K V}
    {L : AddSubgroup V} {L' : AddSubgroup V'} (hb : IsLatOf C i b L)
    (h : ∀ x, x ∈ L ↔ e x ∈ L') : IsLatOf C i (tr e b) L' := by sorry
