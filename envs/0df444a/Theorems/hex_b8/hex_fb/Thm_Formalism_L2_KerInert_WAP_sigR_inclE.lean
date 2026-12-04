-- Prove2me | Theorems.hex_b8.hex_fb.Thm_Formalism_L2_KerInert_WAP_sigR_inclE
-- name    : Formalism.L2.KerInert.WAP.sigR_inclE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:55:53.145598+00:00
-- url     : https://prove2.me/theorems/b8fb4e75-b23b-5657-a718-1294355d8edd
-- title:
--   WAP: sig R incl E
-- statement:
--   The WAP construction uses the sig R incl E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L292-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWAPlaces.lean#L292-L297

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_8f.hex_c1.Thm_PI_UnitaryApproxFinWork_sigR_inclE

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

theorem Formalism.L2.KerInert.WAP.sigR_inclE (R : Type) [CommRing R] [Algebra (fixF E) R] (e : E) :
    PI.UnitaryApproxDefs.sigR (sig E) R (PI.UnitaryApproxDefs.inclE (F := fixF E) R e) =
      PI.UnitaryApproxDefs.inclE (F := fixF E) R (star e) := by sorry
