-- Prove2me | Theorems.hex_8d.hex_d1.Thm_GlobalTheory_HomCovolumeFamily_covAt_eq
-- name    : GlobalTheory.HomCovolumeFamily.covAt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:10:13.325445+00:00
-- url     : https://prove2.me/theorems/8dd18025-8eb2-44ff-90d9-ee5edf061728
-- title:
--   Hom Covolume Family: cov At eq
-- statement:
--   The Hom Covolume Family construction uses the cov At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HomLatticeCovolumeEmbeddingFamily.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HomLatticeCovolumeEmbeddingFamily.lean#L43-L51

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_7e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HomLatticeCovolumeEmbeddingFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.HomCovolumeFamily
attribute [local instance] GlobalTheory.HomCovolume.haar_two GlobalTheory.HomCovolume.haar_three
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.HomCovolumeFamily.covAt_eq (hE : IsTotallyComplex E) {j : ℕ} (Λ : Submodule (𝓞 E) (Fin j → E))
    (hΛ : Submodule.IsLattice E Λ) (g : MatInf E j) (hg : 0 < detNorm E j g) :
    covAt E j (latAt E j Λ g) = covStd j Λ / detNorm E j g := by sorry
