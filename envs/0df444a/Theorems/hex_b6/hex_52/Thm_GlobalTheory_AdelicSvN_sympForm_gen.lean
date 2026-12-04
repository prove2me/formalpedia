-- Prove2me | Theorems.hex_b6.hex_52.Thm_GlobalTheory_AdelicSvN_sympForm_gen
-- name    : GlobalTheory.AdelicSvN.sympForm_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:02:03.360512+00:00
-- url     : https://prove2.me/theorems/b6523b15-4c1c-58c9-af30-72d1b9cb2085
-- title:
--   Adelic Sv N: symp Form gen
-- statement:
--   The Adelic Sv N construction uses the symp Form gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesForm.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesForm.lean#L21-L44

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.AdelicSvN

theorem GlobalTheory.AdelicSvN.sympForm_gen {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
    (g : Matrix (κ ⊕ κ) (κ ⊕ κ) F) (hg : g ∈ gens F κ) (v w : κ ⊕ κ → F) :
    sympForm (g *ᵥ v) (g *ᵥ w) = sympForm v w := by sorry
