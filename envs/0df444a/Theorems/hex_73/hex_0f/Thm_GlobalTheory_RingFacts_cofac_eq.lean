-- Prove2me | Theorems.hex_73.hex_0f.Thm_GlobalTheory_RingFacts_cofac_eq
-- name    : GlobalTheory.RingFacts.cofac_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:37:55.709129+00:00
-- url     : https://prove2.me/theorems/730fb272-505e-5ff5-b0d6-628df12a91e0
-- title:
--   Ring Facts: cofac eq
-- statement:
--   The Ring Facts construction uses the cofac eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootProdLinearFactorsStructure.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootProdLinearFactorsStructure.lean#L18-L22

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_50.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.RingFacts
variable {O : Type} [CommRing O] {S : Type} [Fintype S] [DecidableEq S]

theorem GlobalTheory.RingFacts.cofac_eq (a : S → O) (τ : S) :
    cofac a τ = AdjoinRoot.mk (∏ s, (X - Polynomial.C (a s)) : O[X])
      (∏ s ∈ Finset.univ.erase τ, (X - Polynomial.C (a s))) := by sorry
