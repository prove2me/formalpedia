-- Prove2me | Theorems.hex_c1.hex_d1.Thm_GlobalTheory_ToricRational_exists_fixed
-- name    : GlobalTheory.ToricRational.exists_fixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:57:35.17173+00:00
-- url     : https://prove2.me/theorems/c1d17e2d-c0e9-5ebe-bb19-6c0212328227
-- title:
--   Toric Rational: exists fixed
-- statement:
--   The Toric Rational construction uses the exists fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L248-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean#L248-L297

import Mathlib
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CMVal GlobalTheory.HeckeGal IsLocalRing
open GlobalTheory GlobalTheory.ToricRational

theorem GlobalTheory.ToricRational.exists_fixed {Δ Ω C : Type} [CommGroup Δ] [Fintype Δ] [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field C] (j : Ω →+* C)
    (P : Δ → C) (ρ : (Δ →* Ωˣ) → Ω) (h : ∀ r, j (ρ r) = ∑ δ, j (r δ) * P δ) (δ : Δ) :
    ∃ z, j z = P δ ∧ ∀ g : Ω ≃+* Ω, (∀ r, g (ρ r) = ρ ((Units.map g.toMonoidHom).comp r)) → g z = z := by sorry
