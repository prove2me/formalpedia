-- Prove2me | Theorems.hex_9e.hex_10.Thm_Formalism_MainNotions_N_K_TBa_baer_of_div
-- name    : Formalism.MainNotions.N.K.TBa.baer_of_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:46:21.114291+00:00
-- url     : https://prove2.me/theorems/9e105bf5-5b21-5b3d-ac0a-3b25b14db043
-- title:
--   TBa: baer of div
-- statement:
--   The TBa construction uses the baer of div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ContOfInjY.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ContOfInjY.lean#L15-L28

import Definitions.hex_8a.hex_fc.Def_Formalism_AdmissibleDesigns_YtTarget
import Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
import Definitions.hex_1e.hex_33.Def_Formalism_AdmissibleDesigns_ContOfInjY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf

theorem Formalism.MainNotions.N.K.TBa.baer_of_div {R Q : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup Q] [Module R Q]
    (hdiv : ∀ a : R, a ≠ 0 → ∀ y : Q, ∃ q : Q, a • q = y) : Module.Baer R Q := by sorry
