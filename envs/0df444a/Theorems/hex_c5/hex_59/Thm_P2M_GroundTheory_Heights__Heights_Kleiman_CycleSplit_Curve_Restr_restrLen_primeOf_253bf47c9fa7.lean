-- Prove2me | Theorems.hex_c5.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_restrLen_primeOf_253bf47c9fa7
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_restrLen_primeOf_253bf47c9fa7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:44:30.507483+00:00
-- url     : https://prove2.me/theorems/c5595378-9b70-5eaa-ba51-e03ec43fdffc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cycle Split Curve Restr restr Len prime Of 253bf47c9fa7: P2 M Ground Theory Heights  Heights Kleiman Cycle Split Curve Restr restr Len prime Of 253bf47c9fa7
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cycle Split Curve Restr restr Len prime Of 253bf47c9fa7 construction uses the P2 M Ground Theory Heights  Heights Kleiman Cycle Split Curve Restr restr Len prime Of 253bf47c9fa7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitCurveRestr.lean#L238-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCycleSplitCurveRestr.lean#L238-L260

import Mathlib
import Definitions.hex_ae.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CycleSplitCurveRestrSt
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_91.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMemSupport
import Definitions.hex_70.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitCurveRestr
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
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Curve GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Curve.Restr
variable {S : Type u} [CommRing S] {K' : Type w} [Field K'] [Algebra S K'] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_restrLen_primeOf_253bf47c9fa7 (y : Fin (N + 1) → K') {j : Fin (N + 1)} (hyj : y j ≠ 0)
    (F : SubSystem S y K') :
    restrLen (primeOf (S := S) y) F = ((Module.length S F.secs).toNat : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CycleSplit».«Curve».«Restr».«restrLen_primeOf» := P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Curve_Restr_restrLen_primeOf_253bf47c9fa7
