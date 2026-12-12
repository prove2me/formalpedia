-- Prove2me | Theorems.hex_ce.hex_31.Thm_GlobalTheory_GalClosure_finExt_integralClosure
-- name    : GlobalTheory.GalClosure.finExt_integralClosure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:42:46.533569+00:00
-- url     : https://prove2.me/theorems/ce31b19a-452b-56c4-8f7e-831057484b8e
-- title:
--   Gal Closure: fin Ext integral Closure
-- statement:
--   The Gal Closure construction uses the fin Ext integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinExtIntegralClosure.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinExtIntegralClosure.lean#L22-L39

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_2d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinExtIntegralClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.Mum
open GlobalTheory GlobalTheory.GalClosure
variable {R : Type} [CommRing R] [IsDomain R] {E : Type} [Field E] [Algebra (FractionRing R) E]

theorem GlobalTheory.GalClosure.finExt_integralClosure [IsLocalRing R] (hR : Base R) [FiniteDimensional (FractionRing R) E]
    [IsGalois (FractionRing R) E] :
    letI := (baseMap R E).toAlgebra
    ∃ _ : IsLocalRing (integralClosure R E), FinExt (algebraMap R (integralClosure R E)) := by sorry
