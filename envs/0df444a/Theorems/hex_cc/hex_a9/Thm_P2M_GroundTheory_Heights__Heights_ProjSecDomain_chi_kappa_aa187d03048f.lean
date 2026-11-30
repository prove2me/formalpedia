-- Prove2me | Theorems.hex_cc.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_ProjSecDomain_chi_kappa_aa187d03048f
-- name    : P2M_GroundTheory_Heights__Heights_ProjSecDomain_chi_kappa_aa187d03048f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T04:15:31.856807+00:00
-- url     : https://prove2.me/theorems/cca9be12-71d2-4698-842f-af5451fcec66
-- title:
--   P2 M Ground Theory Heights  Heights Proj Sec Domain chi kappa aa187d03048f: P2 M Ground Theory Heights  Heights Proj Sec Domain chi kappa aa187d03048f
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Sec Domain chi kappa aa187d03048f construction uses the P2 M Ground Theory Heights  Heights Proj Sec Domain chi kappa aa187d03048f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PProjSecDomain.lean#L159-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PProjSecDomain.lean#L159-L162

import Mathlib
import Definitions.hex_9f.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsProjSecDomain
import Definitions.hex_ae.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PProjSecDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.ProjSecDomain
variable {n e : ℕ} (W : Ideal (MvPolynomial (Fin n) ℂ)) (A : Matrix (Fin (e + 1)) (Fin n) ℂ)
variable {W A}
variable (W A)
variable {W A}
variable (W A)
variable {W A}

theorem P2M_GroundTheory_Heights__Heights_ProjSecDomain_chi_kappa_aa187d03048f : (chi W A).comp (kappa W A) = algebraMap (Kf e) (S W A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjSecDomain».«chi_kappa» := P2M_GroundTheory_Heights__Heights_ProjSecDomain_chi_kappa_aa187d03048f
