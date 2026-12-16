-- Prove2me | Theorems.hex_ca.hex_e1.Thm_GlobalTheory_Poinc_Sep_Spz_endU_gtTorus_comp
-- name    : GlobalTheory.Poinc.Sep.Spz.endU_gtTorus_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:04:27.292488+00:00
-- url     : https://prove2.me/theorems/cae1f2ae-50e2-5e5a-8110-97c283ae8a5b
-- title:
--   Spz: end U gt Torus comp
-- statement:
--   The Spz construction uses the end U gt Torus comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusSpreadLatticeMapCommutesEndomorphisms.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusSpreadLatticeMapCommutesEndomorphisms.lean#L18-L39

import Mathlib
import Definitions.hex_ac.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndOnId
import Definitions.hex_86.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationEndomorphismClosedFibreTorusCharac
import Definitions.hex_1f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationTorusMonoAndFactor
import Definitions.hex_f2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSpreadLatticeMapCommutesEndomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Sep.Spz Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Spz

theorem GlobalTheory.Poinc.Sep.Spz.endU_gtTorus_comp {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {D : DegData V (maximalIdeal V)}
    {A : PolAV (Sp (FractionRing V))} {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G)
    (E : EndU U.toUnifPre) {κ : Type} [Field κ] {a : V →+* κ} (ha : ∀ x ∈ maximalIdeal V ^ (0 + 1), a x = 0)
    {G₀ : Over (Sp κ)} [GrpObj G₀] {φ : G₀.left ⟶ G.left} (h : IsGrpPullback G₀ G (spMap a) φ) (f₀ : G₀ ⟶ G₀)
    (hf : f₀.left ≫ φ = φ ≫ E.aG.left) :
    GlobalTheory.TorusPart.gtTorus (U.gt 0) ha h ≫ f₀ =
      GlobalTheory.SplitTorus.torusMap (Sp κ) E.h ≫ GlobalTheory.TorusPart.gtTorus (U.gt 0) ha h := by sorry
