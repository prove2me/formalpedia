-- Prove2me | Theorems.hex_b6.hex_05.Thm_GlobalTheory_AdeleIdem_exists_idem
-- name    : GlobalTheory.AdeleIdem.exists_idem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:13:01.845826+00:00
-- url     : https://prove2.me/theorems/b605e0d3-a07b-5683-8dea-9d56aaed769a
-- title:
--   Adele Idem: exists idem
-- statement:
--   The Adele Idem construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OToSAlgebraMap.lean#L85-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OToSAlgebraMap.lean#L85-L104

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_a4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OToSAlgebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
open GlobalTheory GlobalTheory.AdeleIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdeleIdem.exists_idem (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ ε : Formalism.L2.Herm.intAf F E, ε * ε = ε ∧ ∀ (w : Pl E) (v : HeightOneSpectrum (𝓞 F)),
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal →
        (v ∈ S → resS F w ε = 1) ∧ (v ∉ S → resS F w ε = 0) := by sorry
