-- Prove2me | Theorems.hex_72.hex_4c.Thm_Formalism_L2_Pj_GenericSectionMinimum_isIntegral_of_quot
-- name    : Formalism.L2.Pj.GenericSectionMinimum.isIntegral_of_quot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:35:20.18628+00:00
-- url     : https://prove2.me/theorems/724c1937-b5fb-4fb1-9f60-6ab43fe4e4e1
-- title:
--   Generic Section Minimum: is Integral of quot
-- statement:
--   The Generic Section Minimum construction uses the is Integral of quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenericSectionMinimumIntegral.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenericSectionMinimumIntegral.lean#L13-L42

import Definitions.hex_b5.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumT0MulRatioEqOne
import Definitions.hex_f0.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_TotalDegreePderivLt
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenericSectionMinimumIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.GenericSectionMinimum
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain IsLocalRing

theorem Formalism.L2.Pj.GenericSectionMinimum.isIntegral_of_quot {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsArtinianRing A] (x : A)
    (h : ∀ m : Ideal A, m.IsMaximal → IsIntegral R (Ideal.Quotient.mk m x)) : IsIntegral R x := by sorry
