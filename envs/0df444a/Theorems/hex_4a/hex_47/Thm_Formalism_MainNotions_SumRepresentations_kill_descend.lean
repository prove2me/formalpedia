-- Prove2me | Theorems.hex_4a.hex_47.Thm_Formalism_MainNotions_SumRepresentations_kill_descend
-- name    : Formalism.MainNotions.SumRepresentations.kill_descend
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:39:02.305475+00:00
-- url     : https://prove2.me/theorems/4a47afaa-ed8d-4cc2-bfe3-6240ee6362eb
-- title:
--   Sum Representations: kill descend
-- statement:
--   The Sum Representations construction uses the kill descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1026-L1052
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1026-L1052

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology

theorem Formalism.MainNotions.SumRepresentations.kill_descend {O K : Type} [CommRing O] [Field K] (f : O →+* K) (hf : Function.Injective f) {n : ℕ}
    (Mo Go : Matrix (Fin n) (Fin n) O) (p : O[X]) (c : O)
    (h : (aeval (Matrix.toLinAlgEquiv' (Mo.map f) : Module.End K (Fin n → K)) (p.map f)) *
      ((Matrix.toLinAlgEquiv' (Go.map f) : Module.End K (Fin n → K)) -
        algebraMap K (Module.End K (Fin n → K)) (f c)) = 0) :
    aeval Mo p * (Go - c • (1 : Matrix (Fin n) (Fin n) O)) = 0 := by sorry
