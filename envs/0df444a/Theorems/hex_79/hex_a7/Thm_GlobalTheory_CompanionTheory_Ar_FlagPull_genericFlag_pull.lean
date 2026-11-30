-- Prove2me | Theorems.hex_79.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_genericFlag_pull
-- name    : GlobalTheory.CompanionTheory.Ar.FlagPull.genericFlag_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:19:56.847139+00:00
-- url     : https://prove2.me/theorems/79a71cc3-c6c7-5465-8b26-8ad0f5d9557c
-- title:
--   Flag Pull: generic Flag pull
-- statement:
--   The Flag Pull construction uses the generic Flag pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L338-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L338-L394

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {Ω₀ Ω₀' Ω Ω' : Type} [Field Ω₀] [Field Ω₀'] [Field Ω] [Field Ω']

theorem GlobalTheory.CompanionTheory.Ar.FlagPull.genericFlag_pull (fn : Ω₀ →+* Ω) (fn' : Ω₀' →+* Ω') (ψ : Ω₀ ≃+* Ω₀') (i : Ω →+* Ω')
    (hc : fn'.comp ψ.toRingHom = i.comp fn) {E F F' : Type} [AddCommGroup E] [Module Ω₀ E] [Module Ω₀' E]
    (hs : ∀ (a : Ω₀) (e : E), ψ a • e = a • e) [AddCommGroup F] [Module Ω F] [AddCommGroup F'] [Module Ω' F']
    (j₀ : E →+ F) (j : F →+ F') (hj : IsExtOver i j) {S : Type} {r : S → ℕ} (V : S → Submodule Ω₀ E)
    (V' : S → Submodule Ω₀' E) (hV : ∀ s e, e ∈ V' s ↔ e ∈ V s) (b : ∀ s, Fin (r s) → F) (d : ℕ)
    [FiniteDimensional i.fieldRange Ω']
    (h : letI := fn.toAlgebra; IsGenericFlag (Ω' := Ω) j₀ V b d) :
    letI := fn'.toAlgebra
    IsGenericFlag (Ω' := Ω') (j.comp j₀) V' (fun s k => j (b s k)) (Module.finrank i.fieldRange Ω' * d) := by sorry
