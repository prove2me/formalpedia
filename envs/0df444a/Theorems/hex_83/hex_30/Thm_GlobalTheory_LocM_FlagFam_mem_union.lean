-- Prove2me | Theorems.hex_83.hex_30.Thm_GlobalTheory_LocM_FlagFam_mem_union
-- name    : GlobalTheory.LocM.FlagFam.mem_union
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:01:14.26751+00:00
-- url     : https://prove2.me/theorems/83308658-96a8-5812-9dbb-3f33acf8cacf
-- title:
--   Flag Fam: mem union
-- statement:
--   The Flag Fam construction uses the mem union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsUnitNatCastOfLeGenO.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsUnitNatCastOfLeGenO.lean#L47-L49

import Mathlib
import Definitions.hex_ab.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsSMulRegularNatCast
import Definitions.hex_1c.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtOmPHtEval
import Definitions.hex_fc.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHTLatOf
import Definitions.hex_f0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlgOfFlagClSpec
import Definitions.hex_af.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitNatCastOfLeGenO
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
import Theorems.hex_ab.hex_ea.Thm_GlobalTheory_SS_Smoothening_Cov_union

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open GlobalTheory GlobalTheory.LocM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
variable {P : ∀ B : Mdl Y i₀, Lat B → Prop} {Z Z' : Mdl Y i₀}
open GlobalTheory.LocM.FlagFam

theorem GlobalTheory.LocM.FlagFam.mem_union {s s' : FlagFam P Z} {t : Step Y i₀} : t ∈ (s.union s').1 ↔ t ∈ s.1 ∨ t ∈ s'.1 := by sorry
