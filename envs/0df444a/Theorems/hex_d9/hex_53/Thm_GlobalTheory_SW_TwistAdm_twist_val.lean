-- Prove2me | Theorems.hex_d9.hex_53.Thm_GlobalTheory_SW_TwistAdm_twist_val
-- name    : GlobalTheory.SW.TwistAdm.twist_val
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:48:07.138609+00:00
-- url     : https://prove2.me/theorems/d953b26d-53b5-4fa8-abf4-ff974bda413c
-- title:
--   Twist Adm: twist val
-- statement:
--   The Twist Adm construction uses the twist val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/TwistAdmissible.lean#L225-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/TwistAdmissible.lean#L225-L237

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_4e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TwistAdm
variable {E : Type} [Field E] [NumberField E] {n N : ℕ}
variable [IsCMField E]
open Matrix Complex NumberField Filter Topology
open scoped ComplexConjugate ComplexOrder Real Classical
variable {E : Type} [Field E] [NumberField E] {n N : ℕ}
variable [IsCMField E]

theorem GlobalTheory.SW.TwistAdm.twist_val {M R : ℕ} {φ : _root_.GlobalTheory.SW.Fam E n N}
    {𝔛 : _root_.GlobalTheory.SW.Lt E N} (hφ : _root_.GlobalTheory.SW.admitted M R φ)
    (hA : _root_.GlobalTheory.SW.Agree (R * M) 𝔛 (_root_.GlobalTheory.SW.stdL E N))
    {Λ : _root_.GlobalTheory.SW.Lt E n} (hΛ : Λ ∈ _root_.GlobalTheory.SW.Vset E n M)
    (x : Matrix (Fin n) (Fin N) E) (s : ℕ) (hs : s ≡ 1 [MOD R ^ 2])
    (h : ∀ ξ ∈ 𝔛, (R : E) • (x *ᵥ ξ) ∈ Λ) (hx : _root_.GlobalTheory.SW.ColsIn Λ ((R : E) • ((s : E) • x))) :
    _root_.GlobalTheory.SW.twist R 𝔛 φ Λ x = φ Λ ((s : E) • x) := by sorry
