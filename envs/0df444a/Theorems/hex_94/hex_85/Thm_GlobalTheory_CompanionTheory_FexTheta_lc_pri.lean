-- Prove2me | Theorems.hex_94.hex_85.Thm_GlobalTheory_CompanionTheory_FexTheta_lc_pri
-- name    : GlobalTheory.CompanionTheory.FexTheta.lc_pri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:01:04.725804+00:00
-- url     : https://prove2.me/theorems/9485d67e-73be-5d1f-bcdf-5e99225f926f
-- title:
--   Fex Theta: lc pri
-- statement:
--   The Fex Theta construction uses the lc pri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalComponentRationalIdele.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalComponentRationalIdele.lean#L14-L16

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_d1.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta

theorem GlobalTheory.CompanionTheory.FexTheta.lc_pri (v : Pl) (α : ℚˣ) : ((Ad3.R.lc v (pri α) : (Qv v)ˣ) : Qv v) = (((α : ℚˣ) : ℚ) : Qv v) := by sorry
