-- Prove2me | Theorems.hex_af.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_unitAt_of_mul_left
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.unitAt_of_mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:59:54.747128+00:00
-- url     : https://prove2.me/theorems/afe6fadc-4d48-5fac-b121-7a338e65a038
-- title:
--   Mdl: unit At of mul left
-- statement:
--   The Mdl construction uses the unit At of mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitAtOfMulRight.lean#L130-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitAtOfMulRight.lean#L130-L137

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.unitAt_of_mul_left {p : Cpt ξ} {a b : Ω} (h : unitAt ξ p (a * b)) (ha : a ∈ regAt ξ p)
    (hb : b ∈ regAt ξ p) : unitAt ξ p a := by sorry
