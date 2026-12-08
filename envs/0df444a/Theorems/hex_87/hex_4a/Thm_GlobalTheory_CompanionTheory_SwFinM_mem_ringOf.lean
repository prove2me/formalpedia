-- Prove2me | Theorems.hex_87.hex_4a.Thm_GlobalTheory_CompanionTheory_SwFinM_mem_ringOf
-- name    : GlobalTheory.CompanionTheory.SwFinM.mem_ringOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:50:13.084196+00:00
-- url     : https://prove2.me/theorems/874abd82-a48b-54af-8341-eb61a5770475
-- title:
--   Sw Fin M: mem ring Of
-- statement:
--   The Sw Fin M construction uses the mem ring Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/FockLatticeHeights/IntAtEventually.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/FockLatticeHeights/IntAtEventually.lean#L59-L60

import Definitions.hex_04.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_PsiPlaces
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
import Definitions.hex_1a.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueRingStructure
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFiniteIntegralStatement
import Definitions.hex_ac.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_IntAtEventually
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory NumberField IsDedekindDomain
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwFinM
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d : ℕ} {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.CompanionTheory.SwFinM.mem_ringOf {σ : E →ₐ[F] E} (h : PositivityTheory.SiegelWeilFormula.Gunr.IntAt v (PositivityTheory.SiegelWeilFormula.Gunr.basisSet σ bs))
    (x : HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E) : x ∈ GlobalTheory.CompanionTheory.RvRingPf.ringOf h ↔ x ∈ PositivityTheory.SiegelWeilFormula.Gunr.Rv bs v := by sorry
