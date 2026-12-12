-- Prove2me | Theorems.hex_70.hex_d2.Thm_GlobalTheory_CompanionTheory_CapScal_coeff_prod_top
-- name    : GlobalTheory.CompanionTheory.CapScal.coeff_prod_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:40:17.610312+00:00
-- url     : https://prove2.me/theorems/70d29f47-c7df-50e0-89e5-c07c918908c1
-- title:
--   Cap Scal: coeff prod top
-- statement:
--   The Cap Scal construction uses the coeff prod top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L149-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L149-L158

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_b2.hex_c0.Thm_GlobalTheory_LieONB_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial

theorem GlobalTheory.CompanionTheory.CapScal.coeff_prod_top {A : Type} [CommRing A] [Nontrivial A] {κ : Type} (S : Finset κ) (hS : S.Nonempty) (f : κ → A) :
    (∏ a ∈ S, (X + C (f a))).coeff (S.card - 1) = ∑ a ∈ S, f a := by sorry
