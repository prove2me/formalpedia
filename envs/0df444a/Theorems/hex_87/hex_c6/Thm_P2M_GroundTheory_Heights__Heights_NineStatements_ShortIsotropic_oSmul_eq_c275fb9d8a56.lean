-- Prove2me | Theorems.hex_87.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_oSmul_eq_c275fb9d8a56
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_oSmul_eq_c275fb9d8a56
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:09.654133+00:00
-- url     : https://prove2.me/theorems/87c66ef3-65ed-57b8-991a-58cf29619a2d
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic o Smul eq c275fb9d8a56: P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic o Smul eq c275fb9d8a56
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic o Smul eq c275fb9d8a56 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Short Isotropic o Smul eq c275fb9d8a56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L76-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean#L76-L76

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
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
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
omit [NumberField Em] [IsCMField Em]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_oSmul_eq_c275fb9d8a56 (c : 𝓞 Em) (x : Fin N → Em) : c • x = (c : Em) • x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«ShortIsotropic».«oSmul_eq» := P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_oSmul_eq_c275fb9d8a56
