-- Prove2me | Theorems.hex_ca.hex_5a.Thm_Formalism_L2_KerInert_WAP_gen_iff
-- name    : Formalism.L2.KerInert.WAP.gen_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:55:47.816966+00:00
-- url     : https://prove2.me/theorems/ca5a7ca7-544d-5c62-af5e-003186f97d8d
-- title:
--   WAP: gen iff
-- statement:
--   The WAP construction uses the gen iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L49-L60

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

theorem Formalism.L2.KerInert.WAP.gen_iff (P : Ideal (𝓞 E)) (hP : P.IsPrime) (s : 𝓞 E) (r : 𝓞 (fixF E)) (hr : phi E r = s * cj E s) :
    (s ∉ P ∧ ∀ t : 𝓞 E, algebraMap (𝓞 E) E t = star (algebraMap (𝓞 E) E s) → t ∉ P) ↔
      r ∉ P.comap (phi E) := by sorry
