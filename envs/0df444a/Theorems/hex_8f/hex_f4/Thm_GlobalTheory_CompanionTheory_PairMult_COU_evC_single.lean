-- Prove2me | Theorems.hex_8f.hex_f4.Thm_GlobalTheory_CompanionTheory_PairMult_COU_evC_single
-- name    : GlobalTheory.CompanionTheory.PairMult.COU.evC_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:02:25.760791+00:00
-- url     : https://prove2.me/theorems/8ff48a71-0880-5dd8-9856-0dfc923d6c57
-- title:
--   COU: ev C single
-- statement:
--   The COU construction uses the ev C single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairMultiplicityGenericUnitary.lean#L209-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairMultiplicityGenericUnitary.lean#L209-L225

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Definitions.hex_49.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreAnnApply
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Definitions.hex_65.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitary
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.PairMult.COU.evC_single (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) (b : FreeAlgebra ℂ (Bool × Fin n × Fin n)) :
    ∀ v : V, evB lev (c1 E1 E2) (c2 E1 E2) b (Pi.single ∅ v : Cq n V) = Pi.single ∅ (evB lev E1 E2 b v) := by sorry
