-- Prove2me | Theorems.hex_54.hex_3d.Thm_GlobalTheory_KSplit_RightTr_scal_main
-- name    : GlobalTheory.KSplit.RightTr.scal_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:18:53.319771+00:00
-- url     : https://prove2.me/theorems/543d25b7-4f1e-5f14-a231-5c431b8dc035
-- title:
--   Right Tr: scal main
-- statement:
--   The Right Tr construction uses the scal main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepExistsRightTranslation.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedRepExistsRightTranslation.lean#L91-L105

import Mathlib
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_df.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalInducedSpaceIsoStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_4b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjectiveStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepExistsRightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped GlobalTheory.IndLineGL
noncomputable section
open GlobalTheory.RankFibre
open GlobalTheory GlobalTheory.KSplit GlobalTheory.KSplit.RightTr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.KSplit.RightTr.scal_main (ν β : kˣ →* ℂˣ) (a b : ℕ) :
    ∃ ρ : Representation ℂ (GL (Fin (a + b)) k) (indScal ν β a b),
      (∀ g f x, ((ρ g f : indScal ν β a b) : GL (Fin (a + b)) k → ℂ) x = (f : GL (Fin (a + b)) k → ℂ) (x * g)) ∧
      IsSmooth ρ ∧ Nonempty (ρ.Equiv (prod₂ (detRep (Fin a) (ν * β)) (detRep (Fin b) β))) := by sorry
