-- Prove2me | Theorems.hex_d2.hex_04.Thm_GlobalTheory_LocOm_IntIndex_exists_mul_map
-- name    : GlobalTheory.LocOm.IntIndex.exists_mul_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:26:29.202985+00:00
-- url     : https://prove2.me/theorems/d2049642-23a9-5b4b-ae38-14b951a64e5e
-- title:
--   Int Index: exists mul map
-- statement:
--   The Int Index construction uses the exists mul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IndexIntegralMatricesInSubstitutionImage.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IndexIntegralMatricesInSubstitutionImage.lean#L30-L37

import Mathlib
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndexIntegralMatricesInSubstitutionImage
import Theorems.hex_db.hex_bb.Thm_GlobalTheory_SplitLinear_exists_mul_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
noncomputable section
open GlobalTheory GlobalTheory.LocOm GlobalTheory.LocOm.IntIndex
variable {K : Type} [Field K] {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

theorem GlobalTheory.LocOm.IntIndex.exists_mul_map (H : Matrix Y Y K) (G : Matrix Y' Y' K) :
    ∃ B : Matrix Y Y' K →ₗ[K] Matrix Y Y' K, (∀ w, B w = H * w * G) ∧
      LinearMap.det B = G.det ^ Fintype.card Y * H.det ^ Fintype.card Y' := by sorry
