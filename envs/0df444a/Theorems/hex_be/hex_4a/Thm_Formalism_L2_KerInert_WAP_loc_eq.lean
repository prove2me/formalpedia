-- Prove2me | Theorems.hex_be.hex_4a.Thm_Formalism_L2_KerInert_WAP_loc_eq
-- name    : Formalism.L2.KerInert.WAP.loc_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:55:23.653757+00:00
-- url     : https://prove2.me/theorems/be4a8ba7-0509-5b45-8df4-c3560a5b10f1
-- title:
--   WAP: loc eq
-- statement:
--   The WAP construction uses the loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L72-L76

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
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

theorem Formalism.L2.KerInert.WAP.loc_eq (P P' : Ideal (𝓞 E)) (hP : P.IsPrime) (hP' : P'.IsPrime)
    (h : P.comap (phi E) = P'.comap (phi E)) {n : ℕ} (N : Submodule (𝓞 E) (PI.UG.Sp E n)) :
    PI.UG.loc (K := E) P N = PI.UG.loc (K := E) P' N := by sorry
