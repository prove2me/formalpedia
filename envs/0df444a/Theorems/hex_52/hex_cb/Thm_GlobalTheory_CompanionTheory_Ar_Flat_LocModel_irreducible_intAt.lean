-- Prove2me | Theorems.hex_52.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocModel_irreducible_intAt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LocModel.irreducible_intAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:20.196408+00:00
-- url     : https://prove2.me/theorems/52cb865a-b3d5-577b-87b8-1e2bafbf787c
-- title:
--   Loc Model: irreducible int At
-- statement:
--   The Loc Model construction uses the irreducible int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrModelOfNumberFieldPlace.lean#L202-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrModelOfNumberFieldPlace.lean#L202-L230

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocModel
variable {F' : Type} [Field F'] [NumberField F'] (v : HeightOneSpectrum (𝓞 F'))

theorem GlobalTheory.CompanionTheory.Ar.Flat.LocModel.irreducible_intAt {π : intAt v} (hπ : v.valuation F' (π : F') = WithZero.exp (-1 : ℤ)) : Irreducible π := by sorry
