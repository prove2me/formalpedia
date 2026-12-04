-- Prove2me | Theorems.hex_63.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_PairMult_LeviQ_key_lt__b0e80619a956
-- name    : P2M_GlobalTheory_CompanionTheory_PairMult_LeviQ_key_lt__b0e80619a956
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:41.779084+00:00
-- url     : https://prove2.me/theorems/6338c134-efac-50d7-8354-c292aa60cd11
-- title:
--   P2 M Global Theory Companion Theory Pair Mult Levi Q key lt  b0e80619a956: P2 M Global Theory Companion Theory Pair Mult Levi Q key lt  b0e80619a956
-- statement:
--   The P2 M Global Theory Companion Theory Pair Mult Levi Q key lt  b0e80619a956 construction uses the P2 M Global Theory Companion Theory Pair Mult Levi Q key lt  b0e80619a956 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketLeviModuleBoundaryPart.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketLeviModuleBoundaryPart.lean#L19-L23

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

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

theorem P2M_GlobalTheory_CompanionTheory_PairMult_LeviQ_key_lt__b0e80619a956 (p : Pos n) : CompanionTheory.D.LK.key p < (n + 1) * (n + 1) := by sorry

alias «GlobalTheory».«CompanionTheory».«PairMult».«LeviQ».«key_lt'» := P2M_GlobalTheory_CompanionTheory_PairMult_LeviQ_key_lt__b0e80619a956
