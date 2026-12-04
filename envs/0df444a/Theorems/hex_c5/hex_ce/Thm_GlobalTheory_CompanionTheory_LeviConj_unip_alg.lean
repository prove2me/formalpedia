-- Prove2me | Theorems.hex_c5.hex_ce.Thm_GlobalTheory_CompanionTheory_LeviConj_unip_alg
-- name    : GlobalTheory.CompanionTheory.LeviConj.unip_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:28:52.285619+00:00
-- url     : https://prove2.me/theorems/c5ce7a75-9aea-5f5b-86e5-75d5e0582580
-- title:
--   Levi Conj: unip alg
-- statement:
--   The Levi Conj construction uses the unip alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L122-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RegularSemisimpleFlagStabilizer.lean#L122-L139

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_06.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyOfIrreduci
import Definitions.hex_7f.hex_2c.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_RestrictRoots
import Definitions.hex_c4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizer
import Theorems.hex_c9.hex_40.Thm_Formalism_MainNotions_Lnk_Mod_hAD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviConj
open Polynomial
variable {E : Type} [Field E] (s : E →+* E) {n : ℕ}

theorem GlobalTheory.CompanionTheory.LeviConj.unip_alg {ι : Type} [Fintype ι] [DecidableEq ι]
    (P D : Matrix (Fin n) ι E) (A A' : Matrix ι (Fin n) E) (B Bc G : Matrix ι ι E)
    (hAP : A * P = 0) (hAD : A * D = 0) (hAP' : A' * P = 0) (hG : A' * D = G) (hsum : B + G + Bc = 0) :
    (1 + P * A' - D * A + P * Bc * A) * (1 + D * A - P * A' + P * B * A) = 1 := by sorry
