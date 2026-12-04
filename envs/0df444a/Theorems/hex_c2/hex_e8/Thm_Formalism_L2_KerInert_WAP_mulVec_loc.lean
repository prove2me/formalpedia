-- Prove2me | Theorems.hex_c2.hex_e8.Thm_Formalism_L2_KerInert_WAP_mulVec_loc
-- name    : Formalism.L2.KerInert.WAP.mulVec_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:25:03.325587+00:00
-- url     : https://prove2.me/theorems/c2e82d43-6302-5e13-b285-18688db09022
-- title:
--   WAP: mul Vec loc
-- statement:
--   The WAP construction uses the mul Vec loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L359-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L359-L390

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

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
variable {v : HeightOneSpectrum (𝓞 (fixF E))} {n : ℕ}

theorem Formalism.L2.KerInert.WAP.mulVec_loc (Q : Ideal (𝓞 E)) (hv : Q.comap (phi E) = v.asIdeal) {A : Matrix (Fin n) (Fin n) E}
    (hA : MLoc v A) {x : PI.UG.Sp E n} (hx : x ∈ PI.UG.loc (K := E) Q (PI.UG.stdLat E n)) :
    A *ᵥ x ∈ PI.UG.loc (K := E) Q (PI.UG.stdLat E n) := by sorry
