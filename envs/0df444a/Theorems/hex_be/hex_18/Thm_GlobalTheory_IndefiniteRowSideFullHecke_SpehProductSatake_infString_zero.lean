-- Prove2me | Theorems.hex_be.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SpehProductSatake_infString_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake.infString_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:48.295715+00:00
-- url     : https://prove2.me/theorems/be184084-69c0-5e59-ac4c-12249729d544
-- title:
--   Speh Product Satake: inf String zero
-- statement:
--   The Speh Product Satake construction uses the inf String zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SpehProductSatake.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SpehProductSatake.lean#L66-L70

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_55.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SpehProductSatake
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n c : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.SpehProductSatake.infString_zero (n : ℕ) :
    infString n {0} = Finset.univ.val.map fun k : Fin n => ((n : ℂ) - 1) / 2 - (k : ℕ) := by sorry
