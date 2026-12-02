-- Prove2me | Theorems.hex_97.hex_27.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_gramLie_eq_conjTranspose_mul_10032a8f70a4
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_gramLie_eq_conjTranspose_mul_10032a8f70a4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:49.695538+00:00
-- url     : https://prove2.me/theorems/9727453a-0ee5-5f3c-b3fe-0b53548ba17b
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum gram Lie eq conj Transpose mul 10032a8f70a4: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum gram Lie eq conj Transpose mu
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum gram Lie eq conj Transpose mul 10032a8f70a4 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum gram Lie eq conj Transpose mul 10032a8f70a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L146-L151

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexConjugate ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.HermDatum
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
  (A : HermDatum Em Ψ N j)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_gramLie_eq_conjTranspose_mul_10032a8f70a4 (hj : j ≤ N) (P : Matrix (Fin N) (Fin N) ℂ) (τ : Ψ) {ρ : ℕ}
    (v : Fin ρ → Fin N → Em) :
    A.gramLie hj P τ v = (Matrix.of fun c a => A.lieComp hj P τ (v a) c)ᴴ *
      Matrix.of fun c a => A.lieComp hj P τ (v a) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«gramLie_eq_conjTranspose_mul» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_gramLie_eq_conjTranspose_mul_10032a8f70a4
