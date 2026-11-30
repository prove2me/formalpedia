-- Prove2me | Theorems.hex_6a.hex_03.Thm_GlobalTheory_RingAsStable_piS_ne_zero
-- name    : GlobalTheory.RingAsStable.piS_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:05:19.093628+00:00
-- url     : https://prove2.me/theorems/6a036075-0e5a-4ed3-86cf-a8f6c548f17e
-- title:
--   Ring As Stable: pi S ne zero
-- statement:
--   The Ring As Stable construction uses the pi S ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisUniformizerRingStable.lean#L97-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisUniformizerRingStable.lean#L97-L107

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_0f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RingAsStable
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct

theorem GlobalTheory.RingAsStable.piS_ne_zero {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) :
    GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified.piS AI s ≠ 0 := by sorry
