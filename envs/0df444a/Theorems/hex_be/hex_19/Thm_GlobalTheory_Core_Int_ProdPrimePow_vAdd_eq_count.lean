-- Prove2me | Theorems.hex_be.hex_19.Thm_GlobalTheory_Core_Int_ProdPrimePow_vAdd_eq_count
-- name    : GlobalTheory.Core.Int.ProdPrimePow.vAdd_eq_count
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:58.959443+00:00
-- url     : https://prove2.me/theorems/be19c7c0-0c50-4624-9311-02d02e33a634
-- title:
--   Prod Prime Pow: v Add eq count
-- statement:
--   The Prod Prime Pow construction uses the v Add eq count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VAddGeOfMemProdZpow.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VAddGeOfMemProdZpow.lean#L11-L35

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

theorem GlobalTheory.Core.Int.ProdPrimePow.vAdd_eq_count {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (hx : x ≠ 0) :
    vAdd v x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) := by sorry
