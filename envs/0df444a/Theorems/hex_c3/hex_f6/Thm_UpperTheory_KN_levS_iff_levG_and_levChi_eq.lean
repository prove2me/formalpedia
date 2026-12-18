-- Prove2me | Theorems.hex_c3.hex_f6.Thm_UpperTheory_KN_levS_iff_levG_and_levChi_eq
-- name    : UpperTheory.KN.levS_iff_levG_and_levChi_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:00:43.5578+00:00
-- url     : https://prove2.me/theorems/c3f6c985-cfce-5f89-9bde-efc8f7953151
-- title:
--   KN: lev S iff lev G and lev Chi eq
-- statement:
--   The KN construction uses the lev S iff lev G and lev Chi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/LevSIffLevGAndLevChiEq.lean#L17-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/LevSIffLevGAndLevChiEq.lean#L17-L125

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_27.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenTwistViaEmbeddingGoodConjugate
import Definitions.hex_96.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseOfOfPin
import Definitions.hex_03.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SqEqOneOfFixDat
import Definitions.hex_ed.hex_e6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LevSIffLevGAndLevChiEq
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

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

theorem UpperTheory.KN.levS_iff_levG_and_levChi_eq :
    ∀ (D : D7) (X : RealSide D) (X0 : BaseLevelRowSide D) (Y : GlobalTheory.Mem.R3.Read (A3 := X.A3) X.R.toRealDat X.F.lv2 X0) (S : NX.RatDat D.ntw) (YS : NX.NExpRealS X.R X.cG S) (Z : ExportTie YS X.geo.v₀) (c : NChoice D) (w : D.what₂.places.Pl) (j : Fin D.R.m) (H : AtPlace Y Z c w j),
      ∀ ι : KE c w →+* ℂ, (∀ x, ι (c.embW w x) = D.what₂.embLL x) →
      ∀ k : GA D (Vc D j), (k ∈ levS (Vc D j) (X.R.βV j) (Formalism.IndefR.RecTie.datVP X.R.toRealDat j (Y.tupT (D.what₂.muTw w)) (X.R.toRealDat.levR X.F.lv2 false)) ↔ k ∈ Lev.levG (Vc D j) (baseOf Z c w j).F.βS ((baseOf Z c w j).levS (twVia Z.ρ ι))) ∧
      (k ∈ Lev.levG (Vc D j) (baseOf Z c w j).F.βS ((baseOf Z c w j).levS (twVia Z.ρ ι)) → Lev.levChi (Vc D j) (X.R.βV j) (Formalism.IndefR.RecTie.datVP X.R.toRealDat j (Y.tupT (D.what₂.muTw w)) (X.R.toRealDat.levR X.F.lv2 false)) k = Lev.levChi (Vc D j) (baseOf Z c w j).F.βS ((baseOf Z c w j).levS (twVia Z.ρ ι)) k) := by sorry
