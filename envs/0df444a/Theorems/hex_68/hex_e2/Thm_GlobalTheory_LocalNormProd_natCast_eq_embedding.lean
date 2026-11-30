-- Prove2me | Theorems.hex_68.hex_e2.Thm_GlobalTheory_LocalNormProd_natCast_eq_embedding
-- name    : GlobalTheory.LocalNormProd.natCast_eq_embedding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:09:32.491134+00:00
-- url     : https://prove2.me/theorems/68e2eb23-3e86-58e8-97df-5fba4b108a69
-- title:
--   Local Norm Prod: nat Cast eq embedding
-- statement:
--   The Local Norm Prod construction uses the nat Cast eq embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleNormProductInteger.lean#L25-L27

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocalNormProd
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.LocalNormProd.natCast_eq_embedding (n : ℕ) :
    (n : Fv F v) = NumberField.FinitePlace.embedding v (algebraMap (𝓞 F) F (n : 𝓞 F)) := by sorry
