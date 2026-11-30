-- Prove2me | Theorems.hex_b9.hex_9f.Thm_RootFieldNumerics_Ref_ratio_mem
-- name    : RootFieldNumerics.Ref.ratio_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:51:25.13871+00:00
-- url     : https://prove2.me/theorems/b99ffc1e-e0fe-5f48-a21f-664d58930deb
-- title:
--   Ref: ratio mem
-- statement:
--   The Ref construction uses the ratio mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/InvNatCastMem.lean#L73-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/InvNatCastMem.lean#L73-L101

import Mathlib
import Definitions.hex_e0.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapComp
import Definitions.hex_09.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DiscriminantEigenProjector
import Definitions.hex_15.hex_d0.Def_Development_WeilBound_CoreStatements_FlagImmersions_InvNatCastMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar

theorem RootFieldNumerics.Ref.ratio_mem {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {A A₀ t t₀ : Ω} {n : ℤ} (hn : n = 1 ∨ n = -1)
    (n1 : A / t ^ n ≠ 0) (n0 : A₀ / t₀ ^ n ≠ 0) (v1 : A / t ^ n ∈ W) (v2 : (A / t ^ n)⁻¹ ∈ W)
    (v3 : A₀ / t₀ ^ n ∈ W) (v4 : (A₀ / t₀ ^ n)⁻¹ ∈ W) (x1 : t₀ / t ∈ W) (x2 : t / t₀ ∈ W) :
    A₀ / A ∈ W ∧ A / A₀ ∈ W := by sorry
