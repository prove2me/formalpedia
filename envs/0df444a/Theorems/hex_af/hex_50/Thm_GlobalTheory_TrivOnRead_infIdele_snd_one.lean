-- Prove2me | Theorems.hex_af.hex_50.Thm_GlobalTheory_TrivOnRead_infIdele_snd_one
-- name    : GlobalTheory.TrivOnRead.infIdele_snd_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:54:46.319434+00:00
-- url     : https://prove2.me/theorems/af50f89b-1d49-5ddc-955e-7fab7d2ab8db
-- title:
--   Triv On Read: inf Idele snd one
-- statement:
--   The Triv On Read construction uses the inf Idele snd one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharacterTrivialOnSubfieldOfIdelicReading.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeCharacterTrivialOnSubfieldOfIdelicReading.lean#L20-L21

import Mathlib
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost
import Definitions.hex_09.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharacterTrivialOnSubfieldOfIdelicReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Links NumberField IsDedekindDomain
open Formalism.L2.JoinChr Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TrivOnRead
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.TrivOnRead.infIdele_snd_one {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (x : (w.Completion)ˣ) :
    (infIdele K w x : AdeleRing (𝓞 K) K).2 = 1 := by sorry
