-- Prove2me | Theorems.hex_a0.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_adjoin_insert_eq_invAdj
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.adjoin_insert_eq_invAdj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:36:25.043413+00:00
-- url     : https://prove2.me/theorems/a054c00b-a644-4a35-8dfc-9086fd10d4ac
-- title:
--   Mdl: adjoin insert eq inv Adj
-- statement:
--   The Mdl construction uses the adjoin insert eq inv Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelFromLocalPatches.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelFromLocalPatches.lean#L26-L31

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_ce.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelFromLocalPatches
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.adjoin_insert_eq_invAdj (R : Set Ω) (h : Ω) :
    Algebra.adjoin ℚ (insert h⁻¹ R) = invAdj (Algebra.adjoin ℚ R) h := by sorry
