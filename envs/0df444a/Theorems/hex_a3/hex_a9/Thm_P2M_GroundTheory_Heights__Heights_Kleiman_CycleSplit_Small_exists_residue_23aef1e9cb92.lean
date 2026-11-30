-- Prove2me | Theorems.hex_a3.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Small_exists_residue_23aef1e9cb92
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Small_exists_residue_23aef1e9cb92
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:44:20.078653+00:00
-- url     : https://prove2.me/theorems/a3a94a7f-5845-5b78-9202-c536909d75b2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cycle Split Small exists residue 23aef1e9cb92: P2 M Ground Theory Heights  Heights Kleiman Cycle Split Small exists residue 23aef1e9cb92
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cycle Split Small exists residue 23aef1e9cb92 construction uses the P2 M Ground Theory Heights  Heights Kleiman Cycle Split Small exists residue 23aef1e9cb92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitSmall.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitSmall.lean#L20-L28

import Mathlib
import Definitions.hex_89.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsCycleSplitSmall
import Definitions.hex_24.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplit
import Definitions.hex_ed.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LengthQuotientEqLengthH0
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_f6.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationRestrict
import Definitions.hex_91.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMemSupport
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_d2.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeVanish
import Definitions.hex_27.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
universe u w

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Small_exists_residue_23aef1e9cb92 {S : Type u} [CommRing S] {R : Type w} [CommRing R] [Algebra S R]
    (P : Ideal R) [P.IsPrime] :
    ∃ (K : Type w) (_ : Field K) (_ : Algebra S K) (ψ : R →ₐ[S] K), RingHom.ker ψ = P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CycleSplit».«Small».«exists_residue» := P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Small_exists_residue_23aef1e9cb92
