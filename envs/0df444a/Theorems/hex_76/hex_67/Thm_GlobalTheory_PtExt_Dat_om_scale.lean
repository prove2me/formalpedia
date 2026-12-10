-- Prove2me | Theorems.hex_76.hex_67.Thm_GlobalTheory_PtExt_Dat_om_scale
-- name    : GlobalTheory.PtExt.Dat.om_scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:23:08.03239+00:00
-- url     : https://prove2.me/theorems/766737fa-50b2-5a7c-9794-bd4aa2db8c50
-- title:
--   Dat: om scale
-- statement:
--   The Dat construction uses the om scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionDeRhamClassAddSmul.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionDeRhamClassAddSmul.lean#L83-L84

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_f9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionDeRhamClassAddSmul
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]
variable {A : Over (Sp R)} [GrpObj A] {p : ℕ} {G : PDivGroup p R} {t : G.TorsionTower A} {c c' : primDR A}

theorem GlobalTheory.PtExt.Dat.om_scale (r : R) (d : Dat t c) (n : ℕ) : (d.scale r).om n = r • d.om n := by sorry
