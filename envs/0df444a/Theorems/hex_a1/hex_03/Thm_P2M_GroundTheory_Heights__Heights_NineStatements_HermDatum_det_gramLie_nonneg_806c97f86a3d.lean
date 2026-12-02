-- Prove2me | Theorems.hex_a1.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_det_gramLie_nonneg_806c97f86a3d
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_det_gramLie_nonneg_806c97f86a3d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:49.370756+00:00
-- url     : https://prove2.me/theorems/a103288a-bdc3-5b1a-9ae9-d9bae7c96914
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum det gram Lie nonneg 806c97f86a3d: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum det gram Lie nonneg 806c97f86a3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum det gram Lie nonneg 806c97f86a3d construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum det gram Lie nonneg 806c97f86a3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L153-L156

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_det_gramLie_nonneg_806c97f86a3d (hj : j ≤ N) (P : Matrix (Fin N) (Fin N) ℂ) (τ : Ψ) {ρ : ℕ}
    (v : Fin ρ → Fin N → Em) : 0 ≤ (A.gramLie hj P τ v).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«det_gramLie_nonneg» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_det_gramLie_nonneg_806c97f86a3d
