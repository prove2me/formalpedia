-- Prove2me | Theorems.hex_56.hex_04.Thm_GlobalTheory_ConstLat_RelEx_natCast_ne_zero_X
-- name    : GlobalTheory.ConstLat.RelEx.natCast_ne_zero_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:35:15.391424+00:00
-- url     : https://prove2.me/theorems/5604141d-9f9f-5d23-8275-4f80df19c85c
-- title:
--   Rel Ex: nat Cast ne zero X
-- statement:
--   The Rel Ex construction uses the nat Cast ne zero X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NatCastNeZeroG.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NatCastNeZeroG.lean#L66-L73

import Mathlib
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ConstLat
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
open GlobalTheory.ConstLat.RelEx

theorem GlobalTheory.ConstLat.RelEx.natCast_ne_zero_X (V : Cover Y) {m : ℕ} (hm : m ≠ 0) : (m : V.X.functionField) ≠ 0 := by sorry
