-- Prove2me | Theorems.hex_96.hex_b9.Thm_GlobalTheory_CompanionTheory_BZCore_isOpen_stabilizer_standard_lattice
-- name    : GlobalTheory.CompanionTheory.BZCore.isOpen_stabilizer_standard_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:45:17.956485+00:00
-- url     : https://prove2.me/theorems/96b9e93c-8025-5d18-bd02-6a00d2908876
-- title:
--   BZCore: is Open stabilizer standard lattice
-- statement:
--   The BZCore construction uses the is Open stabilizer standard lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenStandardLatticeStabilizer.lean#L25-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenStandardLatticeStabilizer.lean#L25-L45

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_91.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenStandardLatticeStabilizer
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.BZCore
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore

theorem GlobalTheory.CompanionTheory.BZCore.isOpen_stabilizer_standard_lattice {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {d : ℕ} :
    IsOpen {g : GL (Fin d) k | (lat0 : COSub k d).act g = lat0} := by sorry
