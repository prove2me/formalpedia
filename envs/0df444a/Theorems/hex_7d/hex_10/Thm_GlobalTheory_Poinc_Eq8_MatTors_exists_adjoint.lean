-- Prove2me | Theorems.hex_7d.hex_10.Thm_GlobalTheory_Poinc_Eq8_MatTors_exists_adjoint
-- name    : GlobalTheory.Poinc.Eq8.MatTors.exists_adjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:27:22.193205+00:00
-- url     : https://prove2.me/theorems/7d104800-14a8-5052-ac1a-f55fa84f2fb3
-- title:
--   Mat Tors: exists adjoint
-- statement:
--   The Mat Tors construction uses the exists adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixActsOnTorsionLabels.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixActsOnTorsionLabels.lean#L50-L51

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_85.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationEndomorphismOfAdmissibleBase
import Definitions.hex_0a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleAdjointOfGenericAdjointStatement
import Definitions.hex_91.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndomorphismMovesTorsionLatticeByAdjointStatement
import Definitions.hex_71.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFormBundleMatricesAdjointStatement
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerEndomorphismLatticeAdjointStatement
import Definitions.hex_b6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActsOnTorsionLabels
import Theorems.hex_31.hex_58.Thm_GlobalTheory_HeckeTate_exists_adjoint
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Eq8.MatTors

theorem GlobalTheory.Poinc.Eq8.MatTors.exists_adjoint (S a : Matrix (Fin 8) (Fin 8) ℤ) (hS : S.det = 1) : ∃ a', S * a' = a.transpose * S := by sorry
