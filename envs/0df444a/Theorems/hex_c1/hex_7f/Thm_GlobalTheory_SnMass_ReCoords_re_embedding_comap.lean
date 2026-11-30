-- Prove2me | Theorems.hex_c1.hex_7f.Thm_GlobalTheory_SnMass_ReCoords_re_embedding_comap
-- name    : GlobalTheory.SnMass.ReCoords.re_embedding_comap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:00:28.919782+00:00
-- url     : https://prove2.me/theorems/c17fcc84-2591-57fc-953a-c3352ec1c61f
-- title:
--   Re Coords: re embedding comap
-- statement:
--   The Re Coords construction uses the re embedding comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCmExtensionMixedSpaceRealCoords.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCmExtensionMixedSpaceRealCoords.lean#L21-L31

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_aa.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCmExtensionMixedSpaceRealCoords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.ReCoords

theorem GlobalTheory.SnMass.ReCoords.re_embedding_comap {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : InfinitePlace E) (y : F) :
    ((w.comap (algebraMap F E)).embedding y).re = (w.embedding (algebraMap F E y)).re := by sorry
