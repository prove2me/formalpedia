-- Prove2me | Theorems.hex_72.hex_1c.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRW_nsg_pair
-- name    : GlobalTheory.CompanionTheory.SphTheta.SplitRW.nsg_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:20:58.961012+00:00
-- url     : https://prove2.me/theorems/721c5b09-8879-5e8a-b9e9-7c4d5f7a5381
-- title:
--   Split RW: nsg pair
-- statement:
--   The Split RW construction uses the nsg pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIntIndMul.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIntIndMul.lean#L25-L28

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_47.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultHaarConstToRealNeZero
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
variable {F : Type} [Field F]

theorem GlobalTheory.CompanionTheory.SphTheta.SplitRW.nsg_pair {a : F} (ha : a ≠ 0) : Ad3.K.GL2LocalData.nsg (F × F) a = 1 := by sorry
