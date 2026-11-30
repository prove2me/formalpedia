-- Prove2me | Theorems.hex_69.hex_91.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EllipticFibrePrincipalData_isExp_family
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isExp_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:41:15.524125+00:00
-- url     : https://prove2.me/theorems/6991a5ab-7208-5225-a8fd-a72fe8501754
-- title:
--   Elliptic Fibre Principal Data: is Exp family
-- statement:
--   The Elliptic Fibre Principal Data construction uses the is Exp family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L123-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L123-L135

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isExp_family {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) (i : Fin FU.n) {Pe : (FU.Di i).La →+ (Fin g → ℂ)}
    (hP : IsPeriod (FU.Di i) ty Pe) : IsExp Xo.univ.t (FU.u i Pe) (FU.Di i) ty Pe (FU.ex i Pe) := by sorry
