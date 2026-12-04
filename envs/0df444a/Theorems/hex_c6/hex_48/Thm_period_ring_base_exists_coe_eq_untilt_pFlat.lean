-- Prove2me | Theorems.hex_c6.hex_48.Thm_period_ring_base_exists_coe_eq_untilt_pFlat
-- name    : period_ring_base.exists_coe_eq_untilt_pFlat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:23:41.590714+00:00
-- url     : https://prove2.me/theorems/c6482b8b-5249-5b61-9f92-42f5c739c12f
-- title:
--   period ring base: exists coe eq untilt p Flat
-- statement:
--   The period ring base construction uses the exists coe eq untilt p Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/ExistsCoeEqUntiltPFlat.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/ExistsCoeEqUntiltPFlat.lean#L17-L35

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsCoeEqUntiltPFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
variable {l : ℕ} [Fact l.Prime]
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l)

theorem period_ring_base.exists_coe_eq_untilt_pFlat (m : ℕ) : ∃ z : PadicAlgCl l,
    (z : ℂ_[l]) = ((PreTilt.untilt (φi^[m] (pFlat l)) : normInteger ℂ_[l]) : ℂ_[l]) := by sorry
