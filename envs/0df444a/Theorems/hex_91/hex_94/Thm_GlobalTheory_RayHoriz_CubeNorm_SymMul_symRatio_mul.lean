-- Prove2me | Theorems.hex_91.hex_94.Thm_GlobalTheory_RayHoriz_CubeNorm_SymMul_symRatio_mul
-- name    : GlobalTheory.RayHoriz.CubeNorm.SymMul.symRatio_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:23:06.436428+00:00
-- url     : https://prove2.me/theorems/9194c7ac-58ce-5b20-a040-6b8b6c9c90a4
-- title:
--   Sym Mul: sym Ratio mul
-- statement:
--   The Sym Mul construction uses the sym Ratio mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RigidFrameSymmetricRatioSeries.lean#L219-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RigidFrameSymmetricRatioSeries.lean#L219-L270

import Mathlib
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubeRatio
import Definitions.hex_07.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalFrameThetaRelation
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_75.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecLinOfSecScal
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_82.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidFrameSymmetricRatioSeries
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.RayHoriz.CubeNorm
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayHoriz GlobalTheory.RayHoriz.CubeNorm GlobalTheory.RayHoriz.CubeNorm.SymMul

theorem GlobalTheory.RayHoriz.CubeNorm.SymMul.symRatio_mul : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (E : Type) [Field E] [NumberField E]
    [StarRing (𝓞 E)] [Module (𝓞 E) D.X] (oa : D.OAct (𝓞 E)) (S : Type) [Field S] [CharZero S] (x0 : Sp S ⟶ Sp R)
    (ρ : Type) [Fintype ρ] [DecidableEq ρ] (ch : ρ → 𝓞 E →+* S) (u : ρ → (Sp (DualNumber S) ⟶ D.P.A.left))
    (x : ∀ m, overAt x0 (Jet S ρ m) ⟶ D.P.A), IsExp (Ray.actB oa) x0 ch u x → ∀ (e : Fr x0 D.P.L x)
    (H : MvPowerSeries ρ S), GlobalTheory.RayHoriz.IsRigFr x0 D.P.L D.rig x e → GlobalTheory.RayHoriz.ThetaIs x0 D.P.L D.cub.t x e →
    SymRatio x0 D.P.L D.sym x e H → sumSer (Finset.univ : Finset (Fin 2)) H = sumSer {0} H * sumSer {1} H := by sorry
