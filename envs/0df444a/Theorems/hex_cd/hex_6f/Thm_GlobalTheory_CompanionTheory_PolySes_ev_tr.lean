-- Prove2me | Theorems.hex_cd.hex_6f.Thm_GlobalTheory_CompanionTheory_PolySes_ev_tr
-- name    : GlobalTheory.CompanionTheory.PolySes.ev_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:56:08.216519+00:00
-- url     : https://prove2.me/theorems/cd6f44e2-f344-5e18-9466-49c8225d4c0a
-- title:
--   Poly Ses: ev tr
-- statement:
--   The Poly Ses construction uses the ev tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L74-L89

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}

theorem GlobalTheory.CompanionTheory.PolySes.ev_tr (Q : Poly Φ) {T T' : C} (φ : T ⟶ T') (ψ : Q.P T ⟶ Q.P T') (t : Φ.A.obj T')
    (hj : Q.j T ≫ ψ = φ ≫ Q.j T') (ht : t ∈ Φ.J.S T')
    (hX : (Φ.A.map ψ).hom (Q.X T) = Q.X T' + (Φ.A.map (Q.j T')).hom t) (c : ℕ →₀ Φ.A.obj T) :
    (Φ.A.map ψ).hom (ev Q T c) = ev Q T' (tr φ t c) := by sorry
