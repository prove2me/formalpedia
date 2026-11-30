-- Prove2me | Theorems.hex_9a.hex_f0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EllipticFibrePrincipalData_isHomFam_tmul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isHomFam_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:41:11.170385+00:00
-- url     : https://prove2.me/theorems/9af0e4b7-5ad5-5b3b-80c0-af902a639080
-- title:
--   Elliptic Fibre Principal Data: is Hom Fam tmul
-- statement:
--   The Elliptic Fibre Principal Data construction uses the is Hom Fam tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L84-L90

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isHomFam_tmul {R : Type} [CommRing R] {ω : R} {C : Ell H R ω} {D : Datum H} {ε : ℤˣ} {T : PAT H (Sp R)}
    (h : IsTen C D (kForm D ε true) T) : IsHomFam C T.t (⊤ : Submodule (𝓞 E) D.La) ε true (fun a => h.ten.tmul a.1) := by sorry
