-- Prove2me | Theorems.hex_72.hex_20.Thm_GlobalTheory_HeatConn_exists_descData
-- name    : GlobalTheory.HeatConn.exists_descData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:03:23.465878+00:00
-- url     : https://prove2.me/theorems/72209145-8146-5db9-9712-1cf366b384cc
-- title:
--   Heat Conn: exists desc Data
-- statement:
--   The Heat Conn construction uses the exists desc Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescendedHeatConnectionOnAbelianFibre.lean#L21-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescendedHeatConnectionOnAbelianFibre.lean#L21-L47

import Definitions.hex_10.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkDerField
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescendedHeatConnectionOnAbelianFibre
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_8e.hex_d1.Thm_GlobalTheory_ConstThickening_res_app
import Theorems.hex_2b.hex_7b.Thm_GlobalTheory_KS_DerMorK_res_app
import Theorems.hex_1e.hex_89.Thm_GlobalTheory_KS_DerMor_res_app
import Theorems.hex_9e.hex_b7.Thm_GlobalTheory_KS_DlogPol_gs_pbT
import Theorems.hex_73.hex_74.Thm_GlobalTheory_KS_DlogPol_gs_rsT
import Theorems.hex_17.hex_2d.Thm_GlobalTheory_KS_DlogPol_gs_sub
import Theorems.hex_98.hex_ec.Thm_GlobalTheory_KS_GlueDer_pre_mono
import Theorems.hex_d1.hex_d1.Thm_GlobalTheory_KS_GlueDer_res_app
import Theorems.hex_4f.hex_78.Thm_GlobalTheory_KS_GlueDer_rsT_eq
import Theorems.hex_fa.hex_8c.Thm_GlobalTheory_KS_Square_rsT_eq
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_LBGerm_gs_sub
import Theorems.hex_d1.hex_1d.Thm_GlobalTheory_LinDescent_gs_sub
import Theorems.hex_4b.hex_0f.Thm_GlobalTheory_LocDerExtK_rsT_eq
import Theorems.hex_72.hex_c4.Thm_GlobalTheory_PushInv_gs_sub
import Theorems.hex_64.hex_6d.Thm_GlobalTheory_SectionKernel_gs_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HeatConn
open GlobalTheory.KS.GlueDer (rsT_eq res_app pre_mono)
open GlobalTheory.KS.DlogPol (gs_rsT gs_pbT gs_sub)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeatConn

theorem GlobalTheory.HeatConn.exists_descData : ∀ {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O Q.X] {oa : Q.OAct O} (Y : Ray oa) {n : ℕ} {dd : Fin n → Fld Y.H.left} {D : R → R} (h : Heat Y.H Y.q.left Q.P.L dd D) (ν : R), (∀ a, IsField ⊤ (dd a)) → (∀ a V r, dd a V (constFn Y.H.hom V r) = 0) → (∀ a α V f, IsWt Y α V f → IsWt Y α V (dd a V f)) → IsBasic Y h → ∃ (V : h.J → Q.P.A.left.Opens) (E : h.J → Fld Q.P.A.left) (P : ∀ i, Γ(Q.P.A.left, V i)), (∀ i, h.W i = Y.q.left ⁻¹ᵁ V i) ∧ (∀ i, IsLift Q.P.A D (V i) (E i)) ∧ (∀ i V', V' ≤ V i → ∀ f, (Y.q.left.app V').hom (E i V' f) = GlobalTheory.HeatConn.dE h ν i _ ((Y.q.left.app V').hom f)) ∧ ∀ i, (Y.q.left.app (V i)).hom (P i) = rsT (GlobalTheory.HeatConn.pE h ν i) (Y.q.left ⁻¹ᵁ V i) := by sorry
