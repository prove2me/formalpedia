-- Prove2me | Theorems.hex_4e.hex_0d.Thm_UpperTheory_KN_exists_fock_form_eq_of_mem_mtLat
-- name    : UpperTheory.KN.exists_fock_form_eq_of_mem_mtLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:16:59.267512+00:00
-- url     : https://prove2.me/theorems/4e0d15ee-57e3-5e19-8e56-3c0865ff69d7
-- title:
--   KN: exists fock form eq of mem mt Lat
-- statement:
--   The KN construction uses the exists fock form eq of mem mt Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsFockFormEqOfMemMtLat.lean#L21-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsFockFormEqOfMemMtLat.lean#L21-L74

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_16.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteComplexFormsEqTwistComplexFormsFockModel
import Definitions.hex_93.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLatticeTwistedTupleSpanTopStatement
import Definitions.hex_3d.hex_aa.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_IoPTprodInjectiveRangeEqValSpace
import Definitions.hex_a0.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_MemRangeSemilinearOfValuesMemRange
import Definitions.hex_e2.hex_22.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsRationalStructureLowestFormSpace
import Definitions.hex_7c.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ScaledFockFormCoefficientsIntegral
import Definitions.hex_60.hex_09.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ScaledFockFormMemMtLatIff
import Definitions.hex_77.hex_f8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsFockFormEqOfMemMtLat
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_aa.hex_9d.Thm_GlobalTheory_PlaceRead_used_of_tw
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory.PlaceRead
open GlobalTheory.HeightCounting.Up (PrN)

theorem UpperTheory.KN.exists_fock_form_eq_of_mem_mtLat :
    ∀ (D : D7) (X : RealSide D) (X0 : BaseLevelRowSide D) (Y : GlobalTheory.Mem.R3.Read (A3 := X.A3) X.R.toRealDat X.F.lv2 X0) (S : NX.RatDat D.ntw) (YS : NX.NExpRealS X.R X.cG S) (Z : ExportTie YS X.geo.v₀) (c : NChoice D) (w : D.what₂.places.Pl) (j : Fin D.R.m) (H : AtPlace Y Z c w j),
      ∀ ι : KE c w →+* ℂ, (∀ x, ι (c.embW w x) = D.what₂.embLL x) →
      ∀ (u : ∀ τ, lowT (X.R.MW j (sg0 D X.A3.A)) τ), IsLow X j u →
      ∀ κ : ℂ, κ ≠ 0 → IsScale X.R X.geo.v₀ (baseOf Z c w j) κ →
      ∀ F ∈ (baseOf Z c w j).mtLat D.what₂.embLL (labLL D) (intLL D) (twVia Z.ρ ι), ∃ m : D.what₂.MtL (D.what₂.muTw w) (j.1 + 1), F = κ⁻¹ • fockOf Y (used_of_tw H.tw) j u (D.what₂.jMt (D.what₂.muTw w) (j.1 + 1) m) := by sorry
