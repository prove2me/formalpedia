-- Prove2me | Theorems.hex_91.hex_ad.Thm_GlobalTheory_JacLineFiltration_aeval_mem_of_subQuot
-- name    : GlobalTheory.JacLineFiltration.aeval_mem_of_subQuot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:10:45.48209+00:00
-- url     : https://prove2.me/theorems/91adf675-60da-540c-b1de-e69afb755687
-- title:
--   Jac Line Filtration: aeval mem of sub Quot
-- statement:
--   The Jac Line Filtration construction uses the aeval mem of sub Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMirabolicInductionCharacter.lean#L45-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMirabolicInductionCharacter.lean#L45-L65

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirstStatement
import Definitions.hex_b4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPolynomialScalarEval
import Definitions.hex_88.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.JacLineFiltration

theorem GlobalTheory.JacLineFiltration.aeval_mem_of_subQuot {G V X : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup X]
    [Module ℂ X] {π : Representation ℂ G V} (S T : Subrepresentation π)
    {σ : Representation ℂ G X} (ψ : (subQuot S T).Equiv σ) (g : G) (q : Polynomial ℂ)
    (hq : Polynomial.aeval (σ g) q = 0) :
    ∀ w ∈ S.toSubmodule, Polynomial.aeval (π g) q w ∈ T.toSubmodule := by sorry
