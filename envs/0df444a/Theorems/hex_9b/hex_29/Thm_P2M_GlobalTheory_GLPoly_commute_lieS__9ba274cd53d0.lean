-- Prove2me | Theorems.hex_9b.hex_29.Thm_P2M_GlobalTheory_GLPoly_commute_lieS__9ba274cd53d0
-- name    : P2M_GlobalTheory_GLPoly_commute_lieS__9ba274cd53d0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T03:11:14.089345+00:00
-- url     : https://prove2.me/theorems/9b297497-8ab0-5cba-a623-073d0d9321e1
-- title:
--   P2 M Global Theory GLPoly commute lie S  9ba274cd53d0: P2 M Global Theory GLPoly commute lie S  9ba274cd53d0
-- statement:
--   The P2 M Global Theory GLPoly commute lie S  9ba274cd53d0 construction uses the P2 M Global Theory GLPoly commute lie S  9ba274cd53d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLaplacianPolynomialKillsHarishChandraFinit.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLaplacianPolynomialKillsHarishChandraFinit.lean#L22-L24

import Mathlib
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirGlFactorEmbeddingMemCapelliAlgebra
import Definitions.hex_ad.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInvariantLaplacianEqCasimirDecomposition
import Definitions.hex_7b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyAnnihilatesCommutingLinearCombination
import Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKTypeStatement
import Definitions.hex_ff.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteLieAction
import Definitions.hex_62.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic GlobalTheory.HCAlpha
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLPoly
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_GLPoly_commute_lieS__9ba274cd53d0 {z : Module.End ℂ (Sm E a)} (hz : ∀ X, Commute z (lie E a X)) (i j : Fin a) (x : Cinf E) :
    Commute z (lieS E a i j x) := by sorry

alias «GlobalTheory».«GLPoly».«commute_lieS'» := P2M_GlobalTheory_GLPoly_commute_lieS__9ba274cd53d0
