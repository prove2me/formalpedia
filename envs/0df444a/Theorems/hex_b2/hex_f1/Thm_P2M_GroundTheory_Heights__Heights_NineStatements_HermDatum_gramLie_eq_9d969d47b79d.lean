-- Prove2me | Theorems.hex_b2.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_gramLie_eq_9d969d47b79d
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_gramLie_eq_9d969d47b79d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:44:55.704128+00:00
-- url     : https://prove2.me/theorems/b2f160d4-5a2a-5b61-86f7-d9e7fe0bc8a2
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum gram Lie eq 9d969d47b79d: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum gram Lie eq 9d969d47b79d
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum gram Lie eq 9d969d47b79d construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum gram Lie eq 9d969d47b79d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean#L167-L172

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_gramLie_eq_9d969d47b79d (A : HermDatum Em Ψ N j) (hj : j ≤ N) (P : Matrix (Fin N) (Fin N) ℂ) (τ : Ψ)
    {ρ : ℕ} (v : Fin ρ → Fin N → Em) : A.gramLie hj P τ v = gramVec (A.lieFam hj P τ v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«gramLie_eq» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_gramLie_eq_9d969d47b79d
