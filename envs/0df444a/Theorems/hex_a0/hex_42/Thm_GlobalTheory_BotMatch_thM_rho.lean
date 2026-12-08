-- Prove2me | Theorems.hex_a0.hex_42.Thm_GlobalTheory_BotMatch_thM_rho
-- name    : GlobalTheory.BotMatch.thM_rho
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:49:50.045973+00:00
-- url     : https://prove2.me/theorems/a042caba-d790-563e-ba87-30a8b9d8f0ce
-- title:
--   Bot Match: th M rho
-- statement:
--   The Bot Match construction uses the th M rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotPure.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotPure.lean#L109-L118

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzEqPureTensorOfFiniteSlicesStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergStableRelationOfVacuaStatement
import Definitions.hex_d1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerFixedFunctionsProportionalOfSelfDualStatement
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRoute
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemScLatOfMem
import Definitions.hex_e9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatPtLeClosureAndSelfDual
import Definitions.hex_45.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewGramInrInl
import Definitions.hex_8f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartAlgebraMapLiftV
import Definitions.hex_84.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxGraphGraphHeis
import Definitions.hex_4b.hex_a7.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotPure
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
open GlobalTheory.LatVac (liftV)
variable {D : D7} {S T : HSp D} {n k : ℕ} (m : Matrix (Fin n) (Fin k) (AE D) ≃ₗ[AE D] WO S T) (Λ : AddSubgroup (WO S T))
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {Xs : Spc D.host.F D.host.E n} {Ws : Spc D.host.F D.host.E k} (Mo : Model D.sp.cm.sig Xs Ws)

theorem GlobalTheory.BotMatch.thM_rho (hB : ∀ x y, sy Xs Ws x y = symplO S T (m x) (m y)) (ψ : AddChar (AF D.host.F) ℂ)
    (Φ : (Fin n × Fin k → AF D.host.F) → ℂ) (u : Matrix (Fin n) (Fin k) (AE D)) :
    thM m Mo ψ (Mo.co.rho ψ u Φ) = heisO ψ S T (m u) (thM m Mo ψ Φ) := by sorry
