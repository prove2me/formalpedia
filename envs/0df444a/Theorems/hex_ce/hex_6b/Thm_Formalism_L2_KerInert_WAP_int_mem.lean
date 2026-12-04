-- Prove2me | Theorems.hex_ce.hex_6b.Thm_Formalism_L2_KerInert_WAP_int_mem
-- name    : Formalism.L2.KerInert.WAP.int_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:55:18.775137+00:00
-- url     : https://prove2.me/theorems/ce6bb324-5931-5156-9b35-9fcdf3938d91
-- title:
--   WAP: int mem
-- statement:
--   The WAP construction uses the int mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L100-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L100-L105

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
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
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.KerInert.WAP.int_mem (v : HeightOneSpectrum (𝓞 (fixF E))) (r : 𝓞 (fixF E)) :
    algebraMap (fixF E) (v.adicCompletion (fixF E)) (algebraMap (𝓞 (fixF E)) (fixF E) r) ∈
      v.adicCompletionIntegers (fixF E) := by sorry
