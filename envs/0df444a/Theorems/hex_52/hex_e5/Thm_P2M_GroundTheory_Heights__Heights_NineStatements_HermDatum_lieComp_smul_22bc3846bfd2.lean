-- Prove2me | Theorems.hex_52.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_lieComp_smul_22bc3846bfd2
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_lieComp_smul_22bc3846bfd2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:49.949154+00:00
-- url     : https://prove2.me/theorems/52e5a49f-3773-590e-9331-65b505dd698c
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum lie Comp smul 22bc3846bfd2: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum lie Comp smul 22bc3846bfd2
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum lie Comp smul 22bc3846bfd2 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum lie Comp smul 22bc3846bfd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L136-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/GramLieEqConjTransposeMul.lean#L136-L144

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_lieComp_smul_22bc3846bfd2 (hj : j ≤ N) (P : Matrix (Fin N) (Fin N) ℂ) (τ : Ψ) (ω : 𝓞 Em)
    (v : Fin N → Em) (c : Fin (N - j)) :
    A.lieComp hj P τ (ω • v) c = A.emb τ (ω : Em) * A.lieComp hj P τ v c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«lieComp_smul» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_lieComp_smul_22bc3846bfd2
