-- Prove2me | Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
-- name    : GlobalTheory.MiscellaneousLemmas.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:38:52.728921+00:00
-- url     : https://prove2.me/theorems/5ffd9430-3f84-53da-95bb-08f5692137de
-- title:
--   Miscellaneous Lemmas: main
-- statement:
--   The Miscellaneous Lemmas construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ImportsBis.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ImportsBis.lean#L7-L25

import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_fa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ImportsBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MiscellaneousLemmas
open scoped TensorProduct

theorem GlobalTheory.MiscellaneousLemmas.main : ∀ {F E : Type} [inst : Field F] [inst_1 : NumberField F] [inst_2 : Field E] [inst_3 : NumberField E] [inst_4 : Algebra F E] [inst_5 : StarRing E] (V : Formalism.BasicNotions.HSpace E) {k : ℕ} (x : Fin k → Formalism.BasicNotions.HSpace.V V), (∀ w ∈ Formalism.BasicNotions.HSpace.L0 V, ∃ (n : Fin k → ℤ), w = ∑ j : Fin k, n j • x j) → ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)), ∀ y ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc V v, ∃ (a : Fin k → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v), (∀ (j : Fin k), a j ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v) ∧ ∀ (i : Fin (Formalism.BasicNotions.HSpace.rank V)), y i = ∑ j : Fin k, a j ⊗ₜ[F] ((Module.Basis.repr (Formalism.BasicNotions.HSpace.frame V) : Formalism.BasicNotions.HSpace.V V → Fin (Formalism.BasicNotions.HSpace.rank V) →₀ E) (x j) : Fin (Formalism.BasicNotions.HSpace.rank V) → E) i := by sorry
