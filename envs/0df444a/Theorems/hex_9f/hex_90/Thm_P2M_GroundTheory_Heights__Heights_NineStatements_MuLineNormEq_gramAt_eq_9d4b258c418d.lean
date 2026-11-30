-- Prove2me | Theorems.hex_9f.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_gramAt_eq_9d4b258c418d
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_gramAt_eq_9d4b258c418d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:23:21.940387+00:00
-- url     : https://prove2.me/theorems/9f90491f-7d31-5884-b51d-9411ff171096
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Mu Line Norm Eq gram At eq 9d4b258c418d: P2 M Ground Theory Heights  Heights Nine Statements Mu Line Norm Eq gram At eq 9d4b258c418d
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Mu Line Norm Eq gram At eq 9d4b258c418d construction uses the P2 M Ground Theory Heights  Heights Nine Statements Mu Line Norm Eq gram At eq 9d4b258c418d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuLineNormEq.lean#L51-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PMuLineNormEq.lean#L51-L85

import Mathlib
import Definitions.hex_4c.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuLineNormEq
import Definitions.hex_10.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_MuFrameNormIndep
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_c2.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GramMatrices_PGramAtPosDef
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.NineStatements.MuLineNormEq

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_gramAt_eq_9d4b258c418d (D : ComponentData II Ψ K ι Ω E) (τ : Ψ) {z : (Σ k, ι k) → ℂ} (hz : z ∈ D.Xo)
    {b : Fin D.N → E τ} (l : Fin (D.h τ).m)
    (hd : InFrameDomain D.y ((D.h τ).chart l) ((D.h τ).fr l) z) {S : Matrix (Fin D.N) (Fin D.N) Ω}
    (hSe : ∀ q, b q = ∑ p, S p q • (D.h τ).b l p) {Sz : Matrix (Fin D.N) (Fin D.N) ℂ}
    (hSz : ∀ p q, IsValueAt D.y (S p q) z (Sz p q)) :
    LowerBoundFree.gramAt (D.h τ) b z = Szᴴ * (D.h τ).gram l z * Sz := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MuLineNormEq».«gramAt_eq» := P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_gramAt_eq_9d4b258c418d
