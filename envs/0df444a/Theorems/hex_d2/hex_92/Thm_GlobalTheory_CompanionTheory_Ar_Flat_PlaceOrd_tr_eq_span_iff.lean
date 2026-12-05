-- Prove2me | Theorems.hex_d2.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceOrd_tr_eq_span_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd.tr_eq_span_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:57:43.06567+00:00
-- url     : https://prove2.me/theorems/d2926d17-e0d4-5bc5-b63f-7b7d55bd270e
-- title:
--   Place Ord: tr eq span iff
-- statement:
--   The Place Ord construction uses the tr eq span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDvrModelLatticeValuation.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDvrModelLatticeValuation.lean#L22-L26

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_e8.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsConnectedZeroSetOfIsProperStatement
import Definitions.hex_58.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineDegreeSpecialFibreStatement
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_18.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDvrModelLatticeValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd.tr_eq_span_iff {A B : Subring Ω} (h : A = B) (N : Submodule B Ω) (S : Set Ω) :
    tr h N = Submodule.span A S ↔ N = Submodule.span B S := by sorry
