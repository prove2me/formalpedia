-- Prove2me | Theorems.hex_b5.hex_40.Thm_GlobalTheory_TameTau_valuation_algebraMap_int_le_one
-- name    : GlobalTheory.TameTau.valuation_algebraMap_int_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:10:25.60554+00:00
-- url     : https://prove2.me/theorems/b540193a-210f-4317-ae4b-fe4ea4f95f2f
-- title:
--   Tame Tau: valuation algebra Map int le one
-- statement:
--   The Tame Tau construction uses the valuation algebra Map int le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameCharacterIndependentUniformizer.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameCharacterIndependentUniformizer.lean#L10-L12

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_03.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameCharacterIndependentUniformizer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
open GlobalTheory GlobalTheory.TameTau

theorem GlobalTheory.TameTau.valuation_algebraMap_int_le_one {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    (A : ValuationSubring Ω) (x : 𝓞 E) : A.valuation (algebraMap E Ω (x : E)) ≤ 1 := by sorry
