-- Prove2me | Theorems.hex_69.hex_88.Thm_GlobalTheory_ConstLat_isNonarchimedean_w
-- name    : GlobalTheory.ConstLat.isNonarchimedean_w
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:35:11.645601+00:00
-- url     : https://prove2.me/theorems/6988bc1f-4df3-55a8-aa4c-eafaad78391d
-- title:
--   Const Lat: is Nonarchimedean w
-- statement:
--   The Const Lat construction uses the is Nonarchimedean w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNonarchimedeanW.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNonarchimedeanW.lean#L55-L71

import Mathlib
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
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
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.WholeFlag
open GlobalTheory GlobalTheory.ConstLat
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.ConstLat.isNonarchimedean_w {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) : IsNonarchimedean e.w := by sorry
