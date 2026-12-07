-- Prove2me | Theorems.hex_4a.hex_6e.Thm_GlobalTheory_CompanionTheory_BZCore_vecMulVec_single_mul_self
-- name    : GlobalTheory.CompanionTheory.BZCore.vecMulVec_single_mul_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:47:17.758085+00:00
-- url     : https://prove2.me/theorems/4a6e2b6f-f6eb-562c-a6f6-b33470017368
-- title:
--   BZCore: vec Mul Vec single mul self
-- statement:
--   The BZCore construction uses the vec Mul Vec single mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrbitGLNearOne.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrbitGLNearOne.lean#L41-L48

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_f9.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrbitGLNearOne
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {d : ℕ}

theorem GlobalTheory.CompanionTheory.BZCore.vecMulVec_single_mul_self (i : Fin d) (u : Fin d → k) :
    vecMulVec u (Pi.single i (1 : k)) * vecMulVec u (Pi.single i (1 : k)) =
      u i • vecMulVec u (Pi.single i (1 : k)) := by sorry
