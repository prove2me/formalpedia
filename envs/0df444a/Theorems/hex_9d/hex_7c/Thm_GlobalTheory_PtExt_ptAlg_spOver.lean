-- Prove2me | Theorems.hex_9d.hex_7c.Thm_GlobalTheory_PtExt_ptAlg_spOver
-- name    : GlobalTheory.PtExt.ptAlg_spOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:41:04.900556+00:00
-- url     : https://prove2.me/theorems/9d7c1b2a-927a-5c73-ad04-943842c1c65b
-- title:
--   Pt Ext: pt Alg sp Over
-- statement:
--   The Pt Ext construction uses the pt Alg sp Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PtAlgSpOver.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PtAlgSpOver.lean#L39-L41

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]
variable {D E E' : Type} [CommRing D] [Algebra R D] [CommRing E] [Algebra R E] [CommRing E'] [Algebra R E']

theorem GlobalTheory.PtExt.ptAlg_spOver (α : D →ₐ[R] E) : ptAlg (spOver α) = α := by sorry
