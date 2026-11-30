-- Prove2me | Theorems.hex_80.hex_6f.Thm_GlobalTheory_Mem_Col2_ThetaVec_th0Char_add
-- name    : GlobalTheory.Mem.Col2.ThetaVec.th0Char_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T23:32:10.698967+00:00
-- url     : https://prove2.me/theorems/806f952b-febc-4bd2-9d22-0fe244467593
-- title:
--   Theta Vec: th0 Char add
-- statement:
--   The Theta Vec construction uses the th0 Char add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodLatticeSesquilinearFormIsHerm.lean#L174-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodLatticeSesquilinearFormIsHerm.lean#L174-L181

import Mathlib
import Definitions.hex_d1.hex_7b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_ProductThetaMem
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_HasSumLocallyUniformlyWeierstrassZetaExcept
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_0b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLatticeSesquilinearFormIsHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ThetaVec
open Formalism.L2.Th1 Formalism.L2.Th1.H Complex GlobalTheory.ThetaInter
open scoped BigOperators ComplexConjugate Real
variable (L : PeriodPair)

theorem GlobalTheory.Mem.Col2.ThetaVec.th0Char_add (ω₀ : ℂ) {a b : ℂ} (ha : a ∈ L.lattice) (hb : b ∈ L.lattice) :
    F.thetaZeroCharacter L ω₀ (a + b) = F.thetaZeroCharacter L ω₀ a * F.thetaZeroCharacter L ω₀ b * cexp (π * I * (altE (form1 L) a b : ℂ)) := by sorry
