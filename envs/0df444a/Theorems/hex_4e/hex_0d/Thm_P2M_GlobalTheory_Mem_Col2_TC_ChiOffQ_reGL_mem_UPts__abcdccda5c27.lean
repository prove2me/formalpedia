-- Prove2me | Theorems.hex_4e.hex_0d.Thm_P2M_GlobalTheory_Mem_Col2_TC_ChiOffQ_reGL_mem_UPts__abcdccda5c27
-- name    : P2M_GlobalTheory_Mem_Col2_TC_ChiOffQ_reGL_mem_UPts__abcdccda5c27
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:15.379208+00:00
-- url     : https://prove2.me/theorems/4e0d801c-1653-5f34-8e3a-745c98750136
-- title:
--   P2 M Global Theory Mem Col2 TC Chi Off Q re GL mem UPts  abcdccda5c27: P2 M Global Theory Mem Col2 TC Chi Off Q re GL mem UPts  abcdccda5c27
-- statement:
--   The P2 M Global Theory Mem Col2 TC Chi Off Q re GL mem UPts  abcdccda5c27 construction uses the P2 M Global Theory Mem Col2 TC Chi Off Q re GL mem UPts  abcdccda5c27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelJCharacterEqMemberOffPlaces.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelJCharacterEqMemberOffPlaces.lean#L88-L95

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_Mem_Col2_TC_ChiOffQ_reGL_mem_UPts__abcdccda5c27 {a b : ℕ} (h : a = b) (σ : E →ₐ[F] E) (J : Matrix (Fin a) (Fin a) E)
    (J' : Matrix (Fin b) (Fin b) E) (hJ : ∀ x y, J' x y = J (Fin.cast h.symm x) (Fin.cast h.symm y))
    (R : Type) [CommRing R] [Algebra F R] (g : GL (Fin a) (E ⊗[F] R)) (hg : g ∈ UPts σ J R) :
    reGL h _ g ∈ UPts σ J' R := by sorry

alias «GlobalTheory».«Mem».«Col2».«TC».«ChiOffQ».«reGL_mem_UPts'» := P2M_GlobalTheory_Mem_Col2_TC_ChiOffQ_reGL_mem_UPts__abcdccda5c27
