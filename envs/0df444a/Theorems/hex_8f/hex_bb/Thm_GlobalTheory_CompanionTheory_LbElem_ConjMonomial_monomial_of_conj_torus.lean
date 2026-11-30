-- Prove2me | Theorems.hex_8f.hex_bb.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_monomial_of_conj_torus
-- name    : GlobalTheory.CompanionTheory.LbElem.ConjMonomial.monomial_of_conj_torus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:19:01.377967+00:00
-- url     : https://prove2.me/theorems/8fbb1c55-f60b-511d-923e-3b9d605283b0
-- title:
--   Conj Monomial: monomial of conj torus
-- statement:
--   The Conj Monomial construction uses the monomial of conj torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialOfConjTorus.lean#L69-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialOfConjTorus.lean#L69-L144

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.ConjMonomial
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LbElem.ConjMonomial.monomial_of_conj_torus : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], ∀ (N : ℕ) (y D D' : GL (Fin N) k), D ∈ PositivityTheory.Lbc.Tor k N →
    D' ∈ PositivityTheory.Lbc.Tor k N →
    (∀ i j : Fin N, i ≠ j →
      (D' : Matrix (Fin N) (Fin N) k) i i ≠ (D' : Matrix (Fin N) (Fin N) k) j j) →
    y⁻¹ * D * y = D' →
    ∃ (σ : Equiv.Perm (Fin N)) (w : GL (Fin N) k), (w : Matrix (Fin N) (Fin N) k) = σ.permMatrix k ∧
      ∃ s ∈ PositivityTheory.Lbc.Tor k N, y = w * s := by sorry
