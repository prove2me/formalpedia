-- Prove2me | Theorems.hex_76.hex_34.Thm_Formalism_MainNotions_ColumnSystems_Pf_wj_smul_pow
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wj_smul_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:53:36.198264+00:00
-- url     : https://prove2.me/theorems/76344779-5494-45aa-9860-f5197607db1b
-- title:
--   Pf: wj smul pow
-- statement:
--   The Pf construction uses the wj smul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Lemma44IdentityOfRawTail.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Lemma44IdentityOfRawTail.lean#L31-L35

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
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}

theorem Formalism.MainNotions.ColumnSystems.Pf.wj_smul_pow {w : O} {j : ℕ} {P : MvPolynomial σ (KK O)} (h : InWj w P j) (e : ℕ) :
    InWj w ((w ^ e) • P) (j + e) := by sorry
