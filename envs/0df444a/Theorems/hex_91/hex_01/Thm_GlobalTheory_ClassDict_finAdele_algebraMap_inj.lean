-- Prove2me | Theorems.hex_91.hex_01.Thm_GlobalTheory_ClassDict_finAdele_algebraMap_inj
-- name    : GlobalTheory.ClassDict.finAdele_algebraMap_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:53:45.208496+00:00
-- url     : https://prove2.me/theorems/91016284-388a-4d9b-8a34-6520fd40fd04
-- title:
--   Class Dict: fin Adele algebra Map inj
-- statement:
--   The Class Dict construction uses the fin Adele algebra Map inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinAdeleAlgebraMapInj.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinAdeleAlgebraMapInj.lean#L78-L91

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_2d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinAdeleAlgebraMapInj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.ClassDict

theorem GlobalTheory.ClassDict.finAdele_algebraMap_inj (F : Type) [Field F] [NumberField F] :
    Function.Injective (algebraMap F (FiniteAdeleRing (𝓞 F) F)) := by sorry
