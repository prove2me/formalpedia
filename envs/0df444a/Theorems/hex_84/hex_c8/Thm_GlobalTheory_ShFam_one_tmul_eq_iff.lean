-- Prove2me | Theorems.hex_84.hex_c8.Thm_GlobalTheory_ShFam_one_tmul_eq_iff
-- name    : GlobalTheory.ShFam.one_tmul_eq_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:20:37.518053+00:00
-- url     : https://prove2.me/theorems/84c86df2-5a76-5289-9a5c-4fcd901b8d8d
-- title:
--   Sh Fam: one tmul eq iff
-- statement:
--   The Sh Fam construction uses the one tmul eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemSupportBDIff.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemSupportBDIff.lean#L64-L72

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct
open GlobalTheory GlobalTheory.ShFam
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
omit [NumberField F]

theorem GlobalTheory.ShFam.one_tmul_eq_iff {Δ Δ' : Y.Dv} : (1 : ℚ) ⊗ₜ[ℤ] Δ = 1 ⊗ₜ Δ' ↔ ∃ q : ℕ, 0 < q ∧ q • Δ = q • Δ' := by sorry
