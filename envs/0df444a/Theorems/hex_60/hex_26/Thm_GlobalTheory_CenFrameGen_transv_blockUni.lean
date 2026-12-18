-- Prove2me | Theorems.hex_60.hex_26.Thm_GlobalTheory_CenFrameGen_transv_blockUni
-- name    : GlobalTheory.CenFrameGen.transv_blockUni
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:35:04.91952+00:00
-- url     : https://prove2.me/theorems/60266246-c52a-5d40-aef9-252a193dca36
-- title:
--   Cen Frame Gen: transv block Uni
-- statement:
--   The Cen Frame Gen construction uses the transv block Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjugateBlockUpperOfEigenfunctionUnipotentType.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjugateBlockUpperOfEigenfunctionUnipotentType.lean#L109-L118

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_35.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsXdAllIff
import Definitions.hex_4c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JumpsCardOfBuilt
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CenterEqSum
import Definitions.hex_bd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompOfOne
import Definitions.hex_61.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockDiagonalWithIdentity
import Definitions.hex_b1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperOfConjGeneric
import Definitions.hex_43.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_G0LiftUnitaryCentralFrame
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_f8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateBlockUpperOfEigenfunctionUnipotentType
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_d5.hex_cd.Thm_GlobalTheory_LiftsToDetOne_transvection
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
noncomputable section
open GlobalTheory GlobalTheory.CenFrameGen
open ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.CenFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
local notation3 "E⁺" => NumberField.maximalRealSubfield E

theorem GlobalTheory.CenFrameGen.transv_blockUni {R : Type} [CommRing R] {r : ℕ} (i j : Fin n) (hij : i.val + 1 = j.val) (c : R) :
    ∀ a e : Fin n, (r ≤ a.val → e.val < r → Matrix.transvection i j c a e = 0) ∧
      (a.val < r → e.val < a.val → Matrix.transvection i j c a e = 0) ∧
      (a.val < r → a = e → Matrix.transvection i j c a e = 1) := by sorry
