-- Prove2me | Theorems.hex_be.hex_d7.Thm_Formalism_MainNotions_TestSideCounting_dvd_of_compl
-- name    : Formalism.MainNotions.TestSideCounting.dvd_of_compl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:53.782204+00:00
-- url     : https://prove2.me/theorems/bed716b5-7ed3-5266-9718-bdcef27ace86
-- title:
--   Test Side Counting: dvd of compl
-- statement:
--   The Test Side Counting construction uses the dvd of compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DvdOfCompl.lean#L85-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DvdOfCompl.lean#L85-L107

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model (Nv)

theorem Formalism.MainNotions.TestSideCounting.dvd_of_compl {O M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M] {nb : ℕ} (B : Fin nb → M)
    (hli : LinearIndependent O B) (T : Submodule O M) (hc : IsCompl (Submodule.span O (Set.range B)) T)
    (ϖ : O) (c : Fin nb → O) (y : M) (h : ∑ b, c b • B b = ϖ • y) : ∀ b, ϖ ∣ c b := by sorry
