-- Prove2me | Theorems.hex_73.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_mem_iSup_of_dual
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeChar0.mem_iSup_of_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:13:03.274271+00:00
-- url     : https://prove2.me/theorems/7393358c-de16-51f6-8363-687bd0ab836d
-- title:
--   Hodge Char0: mem i Sup of dual
-- statement:
--   The Hodge Char0 construction uses the mem i Sup of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptAwayFromPrimes.lean#L147-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptAwayFromPrimes.lean#L147-L183

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
variable {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {R : Subring Ω}

theorem GlobalTheory.CompanionTheory.Ar.HodgeChar0.mem_iSup_of_dual {I : Type} [Fintype I] [DecidableEq I] (V : I → Submodule Ω E) (hind : iSupIndep V)
    (htop : ⨆ s, V s = ⊤) (r : I → ℕ) (b : ∀ s, Fin (r s) → E) (hli : ∀ s, LinearIndependent Ω (b s))
    (hsp : ∀ s, Submodule.span Ω (Set.range (b s)) = V s) (P : I → Submodule R E)
    (hP : ∀ s, P s = Submodule.span R (Set.range (b s))) (x : E)
    (hx : ∀ w : Module.Dual Ω E, (∀ s, ∀ e ∈ P s, w e ∈ R) → w x ∈ R) : x ∈ ⨆ s, P s := by sorry
