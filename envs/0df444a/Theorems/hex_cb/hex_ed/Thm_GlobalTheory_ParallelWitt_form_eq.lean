-- Prove2me | Theorems.hex_cb.hex_ed.Thm_GlobalTheory_ParallelWitt_form_eq
-- name    : GlobalTheory.ParallelWitt.form_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:14:38.65411+00:00
-- url     : https://prove2.me/theorems/cbed0774-06a2-522f-a3cb-b2fc97dc6240
-- title:
--   Parallel Witt: form eq
-- statement:
--   The Parallel Witt construction uses the form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIdxOfParallelSig.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIdxOfParallelSig.lean#L20-L25

import Mathlib
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WittIndexParallel
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_2b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIdxOfParallelSig
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.ParallelWitt
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing

theorem GlobalTheory.ParallelWitt.form_eq {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) (x y : Fin S.rank → E) :
    S.hT (S.frame.equivFun.symm x) (S.frame.equivFun.symm y) = star x ⬝ᵥ (S.gram *ᵥ y) := by sorry
