-- Prove2me | Theorems.hex_6e.hex_65.Thm_GlobalTheory_VB_nonempty_basis_of_localizedModule
-- name    : GlobalTheory.VB.nonempty_basis_of_localizedModule
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:08:36.151017+00:00
-- url     : https://prove2.me/theorems/6e6507f4-ab83-5666-a0c2-7b892a524e3f
-- title:
--   VB: nonempty basis of localized Module
-- statement:
--   The VB construction uses the nonempty basis of localized Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorBundleOfFreeStalks.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorBundleOfFreeStalks.lean#L14-L25

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory GlobalTheory.VB

theorem GlobalTheory.VB.nonempty_basis_of_localizedModule {R M N ι : Type*} (B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module B N]
    [IsScalarTower R B N] (S : Submonoid R) [IsLocalization S B] (f : M →ₗ[R] N)
    [IsLocalizedModule S f] (b : Module.Basis ι (Localization S) (LocalizedModule S M)) :
    Nonempty (Module.Basis ι B N) := by sorry
