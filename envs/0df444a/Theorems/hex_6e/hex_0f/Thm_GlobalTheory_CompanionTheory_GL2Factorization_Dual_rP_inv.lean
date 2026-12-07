-- Prove2me | Theorems.hex_6e.hex_0f.Thm_GlobalTheory_CompanionTheory_GL2Factorization_Dual_rP_inv
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.Dual.rP_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:57.348333+00:00
-- url     : https://prove2.me/theorems/6e0f658a-e925-512f-bca9-49f37c6bdfc4
-- title:
--   Dual: r P inv
-- statement:
--   The Dual construction uses the r P inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualProductWhittakerFactor.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualProductWhittakerFactor.lean#L57-L58

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_40.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualProductWhittakerFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.Dual
local notation "rP" => GroundTheory.Automorphic.GL2Classical.realPart

theorem GlobalTheory.CompanionTheory.GL2Factorization.Dual.rP_inv (g : G2) : rP g⁻¹ = (rP g)⁻¹ := by sorry
