-- Prove2me | Theorems.hex_76.hex_47.Thm_GlobalTheory_MomT_IdxBound_apply_mem_of_std
-- name    : GlobalTheory.MomT.IdxBound.apply_mem_of_std
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:18:52.65291+00:00
-- url     : https://prove2.me/theorems/76478af0-27c9-5d47-bb66-f0ece15fefa8
-- title:
--   Idx Bound: apply mem of std
-- statement:
--   The Idx Bound construction uses the apply mem of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexPerDvd.lean#L78-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexPerDvd.lean#L78-L89

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexPerDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.IdxBound
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}

theorem GlobalTheory.MomT.IdxBound.apply_mem_of_std {N' : Submodule (𝓞 E) (Sp E b)} {P : HeightOneSpectrum (𝓞 E)} {y : HomE E a b}
    (hy : ∀ i, y (Pi.single i 1) ∈ localization₂ P.asIdeal N') {v : Sp E a} (hv : v ∈ stdAt E a P) : y v ∈ localization₂ P.asIdeal N' := by sorry
