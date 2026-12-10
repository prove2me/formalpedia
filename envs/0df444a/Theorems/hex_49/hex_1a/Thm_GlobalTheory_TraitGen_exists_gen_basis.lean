-- Prove2me | Theorems.hex_49.hex_1a.Thm_GlobalTheory_TraitGen_exists_gen_basis
-- name    : GlobalTheory.TraitGen.exists_gen_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:11:00.020058+00:00
-- url     : https://prove2.me/theorems/491a7d12-1089-54d9-86bf-414760b05fd5
-- title:
--   Trait Gen: exists gen basis
-- statement:
--   The Trait Gen construction uses the exists gen basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcPolarization.lean#L124-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcPolarization.lean#L124-L152

import Mathlib
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtAt
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_89.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntStepZero
import Definitions.hex_c6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPolarization
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d0.hex_61.Thm_GlobalTheory_DRFlag_basPull_apply
import Theorems.hex_05.hex_35.Thm_GlobalTheory_DRFlag_basPull_repr
import Theorems.hex_1b.hex_f4.Thm_GlobalTheory_DRFlag_exists_affine_basis
import Theorems.hex_38.hex_04.Thm_GlobalTheory_DRFlag_tanPull_tanPull
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory.FlagMod GlobalTheory.Reg GlobalTheory.PolFin
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.DRFlag (basPull basPull_apply basPull_repr tanPull_tanPull exists_affine_basis)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TraitGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β} {S : Type} [CommRing S]

theorem GlobalTheory.TraitGen.exists_gen_basis (y : Sp S ⟶ Z.X) {n : ℕ} (b : Module.Basis (Fin n) S (TanM y Z.t.G)) :
    ∃ g : LB.Gen ((detOm Z).pull y), g.IsGen ∧ ∀ (j : PUnit → MChart Z) (T : Type) [CommRing T] (φ : S →+* T)
      (h : ⊤ ≤ spMap φ ⁻¹ᵁ ((detOm Z).pull y).U j) (x : Sp T ⟶ Z.X) (e : spMap φ ≫ y = x)
      (h' : ⊤ ≤ x ⁻¹ᵁ (j PUnit.unit).U),
      ev (spMap φ) _ h (g.s j).val = rdet ((basPull φ e b).toMatrix (lieBasis (j PUnit.unit) x h')) := by sorry
