-- Prove2me | Theorems.hex_56.hex_ce.Thm_GlobalTheory_LatVac_exists_isVac
-- name    : GlobalTheory.LatVac.exists_isVac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:22:08.802554+00:00
-- url     : https://prove2.me/theorems/56ce5c2f-7559-5089-96b2-1e24e0b085b6
-- title:
--   Lat Vac: exists is Vac
-- statement:
--   The Lat Vac construction uses the exists is Vac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeVacuumFinitePlacesRationalDarboux.lean#L27-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeVacuumFinitePlacesRationalDarboux.lean#L27-L73

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_df.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumOfHeisenbergLatticeStatement
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOneStatement
import Definitions.hex_0b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCmStatement
import Definitions.hex_a2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlacesStatement
import Definitions.hex_4e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompactStatement
import Definitions.hex_b4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSymplecticAddSelfExpansionHalfIdempotentStatement
import Definitions.hex_78.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVacuumFinitePlacesRationalDarboux
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7e.hex_1b.Thm_GlobalTheory_FunObj_exists_isVac
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ alpha beta Num skewGram blk conjU)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.LatVac

theorem GlobalTheory.LatVac.exists_isVac : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    {n d : ℕ} (X : Spc F E n) (Y : Spc F E d) (r s r' s' : ℕ), B.IsGood σ → X.IsHerm σ B r s → Y.IsSkew σ B r' s' →
    ∀ M : Model σ X Y, (∀ x : Matrix (Fin n) (Fin d) E, ∃ y z : Fin n × Fin d → F,
        M.co.e (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.incM F x) = (fun k => algebraMap F (AF F) (y k), fun k => algebraMap F (AF F) (z k))) →
      ∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, ∃ φ : (Fin n × Fin d → Fv F v) → ℂ, M.IsVac B.ψ v φ := by sorry
