-- Prove2me | Theorems.hex_49.hex_1a.Thm_GlobalTheory_MumProd_SumTau_val_tau
-- name    : GlobalTheory.MumProd.SumTau.val_tau
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:12:56.296495+00:00
-- url     : https://prove2.me/theorems/491a9fe2-accc-5e4f-91a6-54258c6e288f
-- title:
--   Sum Tau: val tau
-- statement:
--   The Sum Tau construction uses the val tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSumDegenerationDataFstCubeIso.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSumDegenerationDataFstCubeIso.lean#L52-L58

import Mathlib
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumLeftPull
import Definitions.hex_16.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastExtra
import Definitions.hex_6f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValPsiZeroMulRigK
import Definitions.hex_8f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumInsertKilledCoordinateComp
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInclusionFirstFactorOverAbelianInclusion
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumCompMonHomEqPartialSum
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSumDegenerationDataFstCubeIso
import Theorems.hex_36.hex_ae.Thm_GlobalTheory_ConstFam_val_tau
import Theorems.hex_7e.hex_ab.Thm_GlobalTheory_IotaInj_val_tau
import Theorems.hex_1a.hex_bf.Thm_GlobalTheory_SelfUnif_val_tau
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_TauPull_val_tau
import Theorems.hex_3e.hex_c6.Thm_GlobalTheory_TauValues_val_tau
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
open GlobalTheory GlobalTheory.MumProd GlobalTheory.MumProd.SumTau

theorem GlobalTheory.MumProd.SumTau.val_tau {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (D : DegData R I) (a b : D.toPre.X)
    {z : (TK R).left} {J : ((TK R).left ⟶ D.toPre.P.A.left) → D.toPre.P.L.ι} (hJ : Good D.toPre.P.L z J) :
    val ((pol D).tau a b) (𝟙 _) z J = val (D.toPre.psi (a + b)) (𝟙 _) z J * (val (D.toPre.psi a) (𝟙 _) z J)⁻¹ *
      (val (D.toPre.psi b) (𝟙 _) z J)⁻¹ * (val D.toPre.rigK (𝟙 _) z J)⁻¹ := by sorry
