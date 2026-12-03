-- Prove2me | Theorems.hex_b4.hex_72.Thm_Formalism_MainNotions_N_K_TBb_koEquiv_mk
-- name    : Formalism.MainNotions.N.K.TBb.koEquiv_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:47:47.239258+00:00
-- url     : https://prove2.me/theorems/b4722a97-1400-5f6c-8dc1-ce4ae25c44da
-- title:
--   TBb: ko Equiv mk
-- statement:
--   The TBb construction uses the ko Equiv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/KoEquivSmul.lean#L168-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/KoEquivSmul.lean#L168-L169

import Definitions.hex_63.hex_e4.Def_Formalism_AdmissibleDesigns_TrivialBoundTargetOfDict
import Definitions.hex_80.hex_88.Def_Formalism_AdmissibleDesigns_KoEquivSmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBb
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.MainNotions.N.K.TB
variable {O' : Type} [CommRing O'] [IsDomain O'] {O LL : Type} [CommRing O] [Field LL] [Algebra O LL]
  (σ : O' ≃+* O) (eK : FractionRing O' ≃+* LL)
  (heK : ∀ c : O', eK (algebraMap O' (FractionRing O') c) = algebraMap O LL (σ c))

theorem Formalism.MainNotions.N.K.TBb.koEquiv_mk (x : FractionRing O') :
    koEquiv σ eK heK (Submodule.Quotient.mk x) = Submodule.Quotient.mk (fun _ => eK x) := by sorry
