-- Prove2me | Theorems.hex_b7.hex_d6.Thm_GlobalTheory_TilClass_two_pow_lt
-- name    : GlobalTheory.TilClass.two_pow_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:43:44.55896+00:00
-- url     : https://prove2.me/theorems/b7d6bbee-e727-5b79-b541-1cba5c0a349b
-- title:
--   Til Class: two pow lt
-- statement:
--   The Til Class construction uses the two pow lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TilLatticesOfLevel.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TilLatticesOfLevel.lean#L119-L125

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TilClass
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.TopStep (sumE prH extI redGL)
variable {X : Fields} {Pr : Primes X}

theorem GlobalTheory.TilClass.two_pow_lt (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) :
    2 ^ Module.finrank ℚ X.E < ∏ P ∈ Pr.vT u, Ideal.absNorm P.asIdeal := by sorry
