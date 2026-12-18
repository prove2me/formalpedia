-- Prove2me | Theorems.hex_b5.hex_65.Thm_Formalism_L2_Top4_RemainingDivisionBounds_toRows
-- name    : Formalism.L2.Top4.RemainingDivisionBounds.toRows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:44:04.912643+00:00
-- url     : https://prove2.me/theorems/b5650c3a-2b09-5624-8e41-c70410f19b1a
-- title:
--   Remaining Division Bounds: to Rows
-- statement:
--   The Remaining Division Bounds construction uses the to Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteRealisationChoice.lean#L178-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteRealisationChoice.lean#L178-L198

import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_48.hex_ef.Def_Formalism_LocalToGlobal_IndefiniteReal_TrISepWith
import Definitions.hex_c6.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTP
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_20.hex_33.Def_Formalism_LocalToGlobal_SelSide
import Definitions.hex_cf.hex_31.Def_Formalism_LocalToGlobal_SelSideN
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_29.hex_93.Def_Formalism_LocalToGlobal_KernelLattices_KerPins
import Definitions.hex_3e.hex_13.Def_Formalism_LocalToGlobal_KernelLattices_KerPinsU
import Definitions.hex_36.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KerMtPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_51.hex_a0.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_Cut
import Definitions.hex_78.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeSel
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
import Definitions.hex_84.hex_e6.Def_Formalism_LocalToGlobal_IndefiniteRealisationChoice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_41.hex_4f.Thm_Formalism_L2_DIV_DivTied3_toRows
import Theorems.hex_ff.hex_9f.Thm_Formalism_L2_Top3_BridgeRestT_toRows
import Theorems.hex_f6.hex_09.Thm_Formalism_L2_Top3_BridgeRest_toRows
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f8.hex_fd.Thm_Formalism_MainNotions_G_Joints_F6_c2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
open Formalism Formalism.L2 Formalism.L2.Top4
open Formalism.L2.Top3
attribute [instance] KsChoice.f KsChoice.n KsChoice.a
open Formalism.L2.DIV

theorem Formalism.L2.Top4.RemainingDivisionBounds.toRows {eps : ℝ} {Fm : FamP eps} {Rt : Σ' x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsKernel (Fm.ex x hx i)}
    {Cabs CH : ℝ} (r : RemainingDivisionBounds Fm Cabs CH)
    (pkg : DIVinN Fm → ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (h : Rt.1 ≤ x) (i : Fm.Ix x), Nonempty (DivisionPackageKernel (Rt.2 x hx h i) C Cabs))
    (cut : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∀ μ, Formalism.BasicNotions.DV.Used (Fm.D x i) μ → Formalism.L2.G.ServJoint.CutUp (Fm.D x i) μ)
    (a : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.LocalQuadraticParts.adm2 (Fm.D x i) (Fm.L x i))
    (c2 : Formalism.MainNotions.LocalQuadraticParts.ComplementTwoFamily Fm) (c5 : Formalism.MainNotions.LocalQuadraticParts.ComplementCountFamily Fm) :
    BridgeRowsK Fm Rt Cabs CH := by sorry
