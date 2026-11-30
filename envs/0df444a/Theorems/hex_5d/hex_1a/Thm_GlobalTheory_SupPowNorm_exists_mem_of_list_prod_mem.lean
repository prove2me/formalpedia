-- Prove2me | Theorems.hex_5d.hex_1a.Thm_GlobalTheory_SupPowNorm_exists_mem_of_list_prod_mem
-- name    : GlobalTheory.SupPowNorm.exists_mem_of_list_prod_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:56:05.486675+00:00
-- url     : https://prove2.me/theorems/5d1adc35-bd1a-4ce8-b302-eced82c29dd5
-- title:
--   Sup Pow Norm: exists mem of list prod mem
-- statement:
--   The Sup Pow Norm construction uses the exists mem of list prod mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemOfListProdMem.lean#L153-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemOfListProdMem.lean#L153-L161

import Mathlib
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemSpanIntegers
import Definitions.hex_12.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemOfListProdMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.SupPowNorm
open Formalism.IndefR.Arith
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.SupPowNorm.exists_mem_of_list_prod_mem (P : HeightOneSpectrum (𝓞 E)) :
    ∀ l : List (𝓞 E), l.prod ∈ P.asIdeal → ∃ x ∈ l, x ∈ P.asIdeal
  := by sorry
