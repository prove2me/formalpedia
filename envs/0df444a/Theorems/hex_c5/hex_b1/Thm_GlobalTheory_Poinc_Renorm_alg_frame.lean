-- Prove2me | Theorems.hex_c5.hex_b1.Thm_GlobalTheory_Poinc_Renorm_alg_frame
-- name    : GlobalTheory.Poinc.Renorm.alg_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:36:51.997495+00:00
-- url     : https://prove2.me/theorems/c5b155d4-5650-5f4f-9ae2-195fe4e1602f
-- title:
--   Renorm: alg frame
-- statement:
--   The Renorm construction uses the alg frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRenormalizationRigidificationMultiple.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRenormalizationRigidificationMultiple.lean#L81-L86

import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRenormalizationRigidificationMultiple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
open GlobalTheory.Poinc.Tors
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Renorm

theorem GlobalTheory.Poinc.Renorm.alg_frame {M : Type} [CommGroup M] {g t α r : M} {k : ℤ} (h : t ^ k = α * r ^ (1 : ℤ)) :
    (g * t) ^ k = g ^ (k - 1) * α * (g * r) ^ (1 : ℤ) := by sorry
