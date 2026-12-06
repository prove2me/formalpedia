-- Prove2me | Theorems.hex_8f.hex_22.Thm_GlobalTheory_StarIntegralityLemmas_main
-- name    : GlobalTheory.StarIntegralityLemmas.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:27:42.26853+00:00
-- url     : https://prove2.me/theorems/8f22e380-5b70-586a-9bf1-26b21c53f0cf
-- title:
--   Star Integrality Lemmas: main
-- statement:
--   The Star Integrality Lemmas construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTerExtra.lean#L16-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTerExtra.lean#L16-L51

import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_a0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerExtra
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.StarIntegralityLemmas

theorem GlobalTheory.StarIntegralityLemmas.main : ∀ {K : Type} [inst : Field K] [NumberField K] [inst_2 : StarRing K] {d : ℕ}
    (h : (Fin d → K) →ₗ⋆[K] (Fin d → K) →ₗ[K] K)
    (T : Submodule (NumberField.RingOfIntegers K) (Fin d → K)), Submodule.FG T →
    ∀ (x : Fin d → K), ∃ (s : NumberField.RingOfIntegers K),
      s ≠ (0 : NumberField.RingOfIntegers K) ∧ s • x ∈ Formalism.HermitianLatticesTheory.dual h T := by sorry
