-- Prove2me | Theorems.hex_6a.hex_0c.Thm_GlobalTheory_Poinc_E8Endomorphism_lattice_of_charMap
-- name    : GlobalTheory.Poinc.E8Endomorphism.lattice_of_charMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:43:01.668987+00:00
-- url     : https://prove2.me/theorems/6a0c6b88-5c90-532a-9c57-69977369743a
-- title:
--   E8 Endomorphism: lattice of char Map
-- statement:
--   The E8 Endomorphism construction uses the lattice of char Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerEndomorphismLatticeAdjoint.lean#L22-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerEndomorphismLatticeAdjoint.lean#L22-L54

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_87.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedEighthPowerEndomorphismActsByIntMatri
import Definitions.hex_86.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationEndomorphismClosedFibreTorusCharac
import Definitions.hex_c0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMapOfIntegralMatrixActionStatement
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerEndomorphismLatticeAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.E8Endomorphism
open GlobalTheory.Poinc.Sep.EndCompat

theorem GlobalTheory.Poinc.E8Endomorphism.lattice_of_charMap {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (S a a' : Matrix (Fin 8) (Fin 8) ℤ)
    (hS : S.transpose = S) (hSa : S * a' = a.transpose * S) (c : Fin 8 → (X →+ Y)) (e : Y ≃+ (Fin 8 → X))
    (hT : ∀ y, ∑ v, c v (∑ u, S v u • e y u) = y) (h : Y →+ Y) (hh : ∀ u χ, h (c u χ) = ∑ v, a' u v • c v χ)
    (y : Y) : e (h y) = fun u => ∑ v, a u v • e y v := by sorry
