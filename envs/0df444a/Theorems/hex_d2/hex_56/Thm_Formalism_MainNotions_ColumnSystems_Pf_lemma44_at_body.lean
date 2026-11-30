-- Prove2me | Theorems.hex_d2.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_lemma44_at_body
-- name    : Formalism.MainNotions.ColumnSystems.Pf.lemma44_at_body
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:47:53.497082+00:00
-- url     : https://prove2.me/theorems/d256117f-851b-58e8-99e4-a998f42b95ce
-- title:
--   Pf: lemma44 at body
-- statement:
--   The Pf construction uses the lemma44 at body property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Lemma44IdentityOfRawTail.lean#L198-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Lemma44IdentityOfRawTail.lean#L198-L217

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_a8.hex_10.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SymmetricFamilySpan
import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.lemma44_at_body {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hK : KeptBLAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc)
    (X : Loc) [NeZero X.m] [Fact X.p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF X.p X.n') O] (S : UniformizedDVR X.p O) (hD : D1num X) (hH : HIext C0 CYb Cde Ck CD Cb X)
    (hc : CBound Cc X) (mm : ℝ) (g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n'))
    (hRT : RawTailBody C0 Cde CE1 CE2 X O S.w mm g) (β : GlobalTheory X) (hβ : KeptAll C0 CE1 CE2 X β)
    (s : Syms O C0 CE1 CE2 X) (hs : InSSZ O C0 CE1 CE2 (13 * X.k * X.N1 * X.Q * (X.c : ℝ) + mm) X β s) :
    ∃ F, IsCleanAwayFromPlane X O S.w g (ordFam C0 CE1 CE2 X β) F ∧
      InWj S.w (liftSubst X.p X.n' O S.w 1 (hhLetters X.TT) g F - symFam (KK O) X.p C0 CE1 CE2 X β s) X.c := by sorry
