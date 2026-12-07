-- Prove2me | Theorems.hex_c6.hex_61.Thm_GlobalTheory_TrueGeo_deg_ofW
-- name    : GlobalTheory.TrueGeo.deg_ofW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:37:53.644581+00:00
-- url     : https://prove2.me/theorems/c6613448-f1c9-5975-b675-00fac1c29905
-- title:
--   True Geo: deg of W
-- statement:
--   The True Geo construction uses the deg of W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RingKrullDimIntegers.lean#L660-L661
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RingKrullDimIntegers.lean#L660-L661

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter MeasureTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo
variable {F : Type} [Field F] [NumberField F]
attribute [instance] CxSt.fnCRing CxSt.fnCAlg
open Base
variable [StarRing F]

theorem GlobalTheory.TrueGeo.deg_ofW (C : CxSt F) (Y : Var F) (L : Y.Dv) (W : HLat F) (ι : W.V →ₗ[F] Y.Fn) :
    (ofW C Y L W ι).deg = (Y.inter (fun _ => L) : ℝ) := by sorry
