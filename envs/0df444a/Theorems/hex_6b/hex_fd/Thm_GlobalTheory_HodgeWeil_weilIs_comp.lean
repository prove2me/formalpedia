-- Prove2me | Theorems.hex_6b.hex_fd.Thm_GlobalTheory_HodgeWeil_weilIs_comp
-- name    : GlobalTheory.HodgeWeil.weilIs_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:18:26.444872+00:00
-- url     : https://prove2.me/theorems/6bfd70a4-89f5-5ec7-bc29-347decf88a13
-- title:
--   Hodge Weil: weil Is comp
-- statement:
--   The Hodge Weil construction uses the weil Is comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamPolarizationFormPrimitive.lean#L47-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamPolarizationFormPrimitive.lean#L47-L68

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfRankAtStalk
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_2e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPolarizationFormPrimitive
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HodgeWeil

theorem GlobalTheory.HodgeWeil.weilIs_comp (hC : GlobalTheory.Published.CubeTheorem) {R : Type} [CommRing R] {A B : Over (Sp R)} [GrpObj A] [GrpObj B]
    (hA : IsAbelianScheme A) (hB : IsAbelianScheme B) {P : LB (A ⊗ B).left} (hP : IsDual A B P) {n : ℕ}
    {T T' : Over (Sp R)} {X Y : T ⟶ A ⊗ B} (hX : X ^ n = 1) (hY : Y ^ n = 1) {e : Γ(T.left, ⊤)ˣ}
    (h : Out.WeilIs (A ⊗ B) P (n : ℤ) X Y e) (σ : T' ⟶ T) :
    Out.WeilIs (A ⊗ B) P (n : ℤ) (σ ≫ X) (σ ≫ Y) (Units.map σ.left.appTop.hom.toMonoidHom e) := by sorry
