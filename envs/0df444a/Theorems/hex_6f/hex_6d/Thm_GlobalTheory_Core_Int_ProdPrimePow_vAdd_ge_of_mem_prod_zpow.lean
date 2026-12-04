-- Prove2me | Theorems.hex_6f.hex_6d.Thm_GlobalTheory_Core_Int_ProdPrimePow_vAdd_ge_of_mem_prod_zpow
-- name    : GlobalTheory.Core.Int.ProdPrimePow.vAdd_ge_of_mem_prod_zpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:53:57.347126+00:00
-- url     : https://prove2.me/theorems/6f6d14e0-1154-4143-8a39-cbd5d6016400
-- title:
--   Prod Prime Pow: v Add ge of mem prod zpow
-- statement:
--   The Prod Prime Pow construction uses the v Add ge of mem prod zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VAddGeOfMemProdZpow.lean#L37-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VAddGeOfMemProdZpow.lean#L37-L64

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_c2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VAddGeOfMemProdZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Int GlobalTheory.Core.Int.ProdPrimePow

theorem GlobalTheory.Core.Int.ProdPrimePow.vAdd_ge_of_mem_prod_zpow :
    ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [DecidableEq ι]
      (e : ι ≃ HeightOneSpectrum (𝓞 K)) (S : Finset ι) (n : ι → ℤ) (a : K),
      a ∈ (∏ w ∈ S, ((e w).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (-(n w))) →
      ∀ w : ι, a = 0 ∨ (if w ∈ S then -(n w) else 0) ≤ vAdd (e w) a := by sorry
