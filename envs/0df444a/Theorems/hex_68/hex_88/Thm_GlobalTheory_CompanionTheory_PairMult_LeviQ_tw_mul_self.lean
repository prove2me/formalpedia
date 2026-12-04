-- Prove2me | Theorems.hex_68.hex_88.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_tw_mul_self
-- name    : GlobalTheory.CompanionTheory.PairMult.LeviQ.tw_mul_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:04:16.532123+00:00
-- url     : https://prove2.me/theorems/6888bb70-bca2-5767-ac3f-9e353c91214a
-- title:
--   Levi Q: tw mul self
-- statement:
--   The Levi Q construction uses the tw mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketLeviModuleBoundaryPart.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketLeviModuleBoundaryPart.lean#L40-L41

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_4c.hex_6e.Thm_CompanionTheory_D_LK_Car_tw_mul_self
import Theorems.hex_75.hex_7a.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_tw_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.LeviQ
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PairMult.LeviQ.tw_mul_self (i j : Lt n) : tw i j * tw i j = 1 := by sorry
