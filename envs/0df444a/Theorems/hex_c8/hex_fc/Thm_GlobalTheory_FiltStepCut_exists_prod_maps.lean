-- Prove2me | Theorems.hex_c8.hex_fc.Thm_GlobalTheory_FiltStepCut_exists_prod_maps
-- name    : GlobalTheory.FiltStepCut.exists_prod_maps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:39:41.865091+00:00
-- url     : https://prove2.me/theorems/c8fca64c-b8c6-5720-8a49-2aa91ac3cfd2
-- title:
--   Filt Step Cut: exists prod maps
-- statement:
--   The Filt Step Cut construction uses the exists prod maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompositionSeriesIntertwiningChain.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompositionSeriesIntertwiningChain.lean#L10-L33

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_28.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositionSeriesIntertwiningChain
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open GlobalTheory GlobalTheory.FiltStepCut

theorem GlobalTheory.FiltStepCut.exists_prod_maps {J : Type} [AddCommGroup J] [Module ℂ J] {N : ℕ}
    (S : Fin (N + 1) → Submodule ℂ J) (t₀ : Fin N) (Q : Fin N → Module.End ℂ J)
    (hQ : ∀ t, t ≠ t₀ → ∀ w ∈ S t.succ, Q t w ∈ S t.castSucc) (j j' : Fin (N + 1)) :
    j ≤ j' → (∀ t : Fin N, j ≤ t.castSucc → t.succ ≤ j' → t ≠ t₀) →
      ∃ l : List (Fin N), (∀ t ∈ l, t ≠ t₀) ∧ ∀ w ∈ S j', (l.map Q).prod w ∈ S j := by sorry
