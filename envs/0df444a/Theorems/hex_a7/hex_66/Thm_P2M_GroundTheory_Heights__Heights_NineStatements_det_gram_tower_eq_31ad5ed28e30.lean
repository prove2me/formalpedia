-- Prove2me | Theorems.hex_a7.hex_66.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_det_gram_tower_eq_31ad5ed28e30
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_det_gram_tower_eq_31ad5ed28e30
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:59:05.889254+00:00
-- url     : https://prove2.me/theorems/a7663586-5608-5b56-ab39-8458998156bb
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements det gram tower eq 31ad5ed28e30: P2 M Ground Theory Heights  Heights Nine Statements det gram tower eq 31ad5ed28e30
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements det gram tower eq 31ad5ed28e30 construction uses the P2 M Ground Theory Heights  Heights Nine Statements det gram tower eq 31ad5ed28e30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L76-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L76-L129

import Mathlib
import Definitions.hex_bf.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Covolume
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights.LowerBoundFree
  Module Matrix
open scoped Matrix ComplexConjugate Kronecker
variable {Em : Type} [Field Em] [NumberField Em]
open Classical

theorem P2M_GroundTheory_Heights__Heights_NineStatements_det_gram_tower_eq_31ad5ed28e30 {N : ℕ} (f : (Fin N → Em) →+ (Fin N → Em) →+ ℝ) {I : Submodule (𝓞 Em) (Fin N → Em)}
    {ρ : ℕ} {v : Fin ρ → Fin N → Em} (hv : IsNzFamily I ρ v) {m : ℕ} {b : Fin m → Fin N → Em}
    (hb : IsZBasis I b) :
    (Matrix.of fun p q => f (towerZBasis hv.2.2.1 p : Fin N → Em) (towerZBasis hv.2.2.1 q : Fin N → Em)).det =
      ((Submodule.span (𝓞 Em) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) ^ 2 *
        (Matrix.of fun k l => f (b k) (b l)).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«det_gram_tower_eq» := P2M_GroundTheory_Heights__Heights_NineStatements_det_gram_tower_eq_31ad5ed28e30
