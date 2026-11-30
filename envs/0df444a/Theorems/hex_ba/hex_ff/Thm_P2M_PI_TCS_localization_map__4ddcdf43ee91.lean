-- Prove2me | Theorems.hex_ba.hex_ff.Thm_P2M_PI_TCS_localization_map__4ddcdf43ee91
-- name    : P2M_PI_TCS_localization_map__4ddcdf43ee91
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:44.04948+00:00
-- url     : https://prove2.me/theorems/baffcc8c-88d4-5fe6-8dbc-4882224714b9
-- title:
--   P2 M PI TCS localization map  4ddcdf43ee91: P2 M PI TCS localization map  4ddcdf43ee91
-- statement:
--   The P2 M PI TCS localization map  4ddcdf43ee91 construction uses the P2 M PI TCS localization map  4ddcdf43ee91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L108-L111

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_PI_TCS_localization_map__4ddcdf43ee91 {p : Ideal (𝓞 E)} [p.IsPrime] {L : Submodule (𝓞 E) S.V} (β : S.V ≃ₗ[E] S.V)
    (hβ : ∀ y ∈ L, β y ∈ L) {v : S.V} (hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ p L) : β v ∈ Formalism.HermitianLatticesTheory.localization₂ p L := by sorry

alias «PI».«TCS».«localization_map₂» := P2M_PI_TCS_localization_map__4ddcdf43ee91
