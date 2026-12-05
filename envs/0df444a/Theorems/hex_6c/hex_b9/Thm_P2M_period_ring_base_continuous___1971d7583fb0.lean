-- Prove2me | Theorems.hex_6c.hex_b9.Thm_P2M_period_ring_base_continuous___1971d7583fb0
-- name    : P2M_period_ring_base_continuous___1971d7583fb0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:23:23.138492+00:00
-- url     : https://prove2.me/theorems/6cb9afc8-5c5f-5e58-aeac-d5aa5069c626
-- title:
--   P2 M period ring base continuous   1971d7583fb0: P2 M period ring base continuous   1971d7583fb0
-- statement:
--   The P2 M period ring base continuous   1971d7583fb0 construction uses the P2 M period ring base continuous   1971d7583fb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/ExistsCoeEqUntiltPFlat.lean#L68-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/ExistsCoeEqUntiltPFlat.lean#L68-L96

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

theorem P2M_period_ring_base_continuous___1971d7583fb0 (l : ℕ) [Fact l.Prime] : Continuous (κ : GQ l → ℚ_[l]) := by sorry

alias «period_ring_base».«continuous_κ» := P2M_period_ring_base_continuous___1971d7583fb0
