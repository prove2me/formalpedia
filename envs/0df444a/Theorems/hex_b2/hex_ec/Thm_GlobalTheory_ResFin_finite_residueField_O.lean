-- Prove2me | Theorems.hex_b2.hex_ec.Thm_GlobalTheory_ResFin_finite_residueField_O
-- name    : GlobalTheory.ResFin.finite_residueField_O
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:59:18.504696+00:00
-- url     : https://prove2.me/theorems/b2ecfa0f-81d9-52c9-8453-5cdbb2b1a721
-- title:
--   Res Fin: finite residue Field O
-- statement:
--   The Res Fin construction uses the finite residue Field O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelLocalRingResidueFieldFiniteOfClosedPoint.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelLocalRingResidueFieldFiniteOfClosedPoint.lean#L9-L18

import Mathlib
import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_29.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingResidueFieldFiniteOfClosedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory GlobalTheory.ResFin

theorem GlobalTheory.ResFin.finite_residueField_O : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (M : RatModel o Ω)
    (x : M.Z), IsClosed ({x} : Set M.Z) → Finite (ResidueField (M.O x)) := by sorry
