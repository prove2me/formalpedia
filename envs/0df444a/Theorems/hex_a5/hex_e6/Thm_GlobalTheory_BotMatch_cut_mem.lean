-- Prove2me | Theorems.hex_a5.hex_e6.Thm_GlobalTheory_BotMatch_cut_mem
-- name    : GlobalTheory.BotMatch.cut_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:49:18.088974+00:00
-- url     : https://prove2.me/theorems/a5e6703a-cb7c-580c-9dfd-4ed08c2c66f2
-- title:
--   Bot Match: cut mem
-- statement:
--   The Bot Match construction uses the cut mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotPure.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotPure.lean#L56-L58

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
import Theorems.hex_09.hex_ed.Thm_Formalism_ExtensionFiltration_HermitianIdempotentFrameLemmas_cut_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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

theorem GlobalTheory.BotMatch.cut_mem (v : Pl D.host.F) {x : WO S T} (hx : x ∈ latA ΛS ΛT) :
    liftV v (1 : Fv D.host.F v) • m.symm x ∈ lattice₂ m (latA ΛS ΛT) v := by sorry
