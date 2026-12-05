-- Prove2me | Theorems.hex_b4.hex_ea.Thm_P2M_GlobalTheory_Mem_Col2_TC_ChiOffQ_bc_reGL__f119eada5643
-- name    : P2M_GlobalTheory_Mem_Col2_TC_ChiOffQ_bc_reGL__f119eada5643
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:15.417501+00:00
-- url     : https://prove2.me/theorems/b4ea9557-4f0c-5ec7-a2b8-966e54848785
-- title:
--   P2 M Global Theory Mem Col2 TC Chi Off Q bc re GL  f119eada5643: P2 M Global Theory Mem Col2 TC Chi Off Q bc re GL  f119eada5643
-- statement:
--   The P2 M Global Theory Mem Col2 TC Chi Off Q bc re GL  f119eada5643 construction uses the P2 M Global Theory Mem Col2 TC Chi Off Q bc re GL  f119eada5643 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelJCharacterEqMemberOffPlaces.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelJCharacterEqMemberOffPlaces.lean#L81-L84

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelJCharacterEqMemberOffPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChiOffQ
open Formalism.UG.P

theorem P2M_GlobalTheory_Mem_Col2_TC_ChiOffQ_bc_reGL__f119eada5643 {a b : ℕ} (h : a = b) {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : GL (Fin a) R) :
    bc φ (reGL h R g) = reGL h S (bc φ g) := by sorry

alias «GlobalTheory».«Mem».«Col2».«TC».«ChiOffQ».«bc_reGL'» := P2M_GlobalTheory_Mem_Col2_TC_ChiOffQ_bc_reGL__f119eada5643
