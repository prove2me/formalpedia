-- Prove2me | Theorems.hex_89.hex_e5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EllipticFibrePrincipalData_isKForm_kForm
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isKForm_kForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:06:32.937997+00:00
-- url     : https://prove2.me/theorems/89e53d80-32d0-5d27-8e85-d949af2de7e0
-- title:
--   Elliptic Fibre Principal Data: is KForm k Form
-- statement:
--   The Elliptic Fibre Principal Data construction uses the is KForm k Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L53-L54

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isKForm_kForm (D : Datum H) (ε : ℤˣ) : IsKForm D ε (kForm D ε true) := by sorry
