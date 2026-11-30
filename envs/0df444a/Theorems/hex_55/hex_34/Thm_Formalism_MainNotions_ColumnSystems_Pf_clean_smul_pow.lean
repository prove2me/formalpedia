-- Prove2me | Theorems.hex_55.hex_34.Thm_Formalism_MainNotions_ColumnSystems_Pf_clean_smul_pow
-- name    : Formalism.MainNotions.ColumnSystems.Pf.clean_smul_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:13:04.278735+00:00
-- url     : https://prove2.me/theorems/55349cf4-7190-57c4-8532-243bbe4f69ad
-- title:
--   Pf: clean smul pow
-- statement:
--   The Pf construction uses the clean smul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Lemma44IdentityOfRawTail.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Lemma44IdentityOfRawTail.lean#L92-L102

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
variable (X : Loc) [Fact X.p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O] (w : O)
  (g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n'))
variable {X O w g}

theorem Formalism.MainNotions.ColumnSystems.Pf.clean_smul_pow {o e : ℕ} {F : MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) (KK O)}
    (hF : IsCleanAwayFromPlane X O w g (o + e) F) : IsCleanAwayFromPlane X O w g o ((w ^ e) • F) := by sorry
