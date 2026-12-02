-- Prove2me | Theorems.hex_c9.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_card_zBasis_eq_mul_finrank_352092b2a9be
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_card_zBasis_eq_mul_finrank_352092b2a9be
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:59:05.79087+00:00
-- url     : https://prove2.me/theorems/c9eb6cd7-a74a-5864-b4c2-f24ad6104eed
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements card z Basis eq mul finrank 352092b2a9be: P2 M Ground Theory Heights  Heights Nine Statements card z Basis eq mul finrank 352092b2a9be
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements card z Basis eq mul finrank 352092b2a9be construction uses the P2 M Ground Theory Heights  Heights Nine Statements card z Basis eq mul finrank 352092b2a9be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L37-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean#L37-L72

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_card_zBasis_eq_mul_finrank_352092b2a9be {N : ℕ} {I : Submodule (𝓞 Em) (Fin N → Em)} {ρ : ℕ} {v : Fin ρ → Fin N → Em}
    (hv : IsNzFamily I ρ v) {m : ℕ} {b : Fin m → Fin N → Em} (hb : IsZBasis I b) :
    m = ρ * finrank ℚ Em := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«card_zBasis_eq_mul_finrank» := P2M_GroundTheory_Heights__Heights_NineStatements_card_zBasis_eq_mul_finrank_352092b2a9be
