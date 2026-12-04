-- Prove2me | Theorems.hex_cc.hex_92.Thm_GlobalTheory_CompanionTheory_HeckeJacquet_mem_unipRad_of_entries
-- name    : GlobalTheory.CompanionTheory.HeckeJacquet.mem_unipRad_of_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:13:16.186631+00:00
-- url     : https://prove2.me/theorems/cc9246aa-232d-519e-95f8-8987892b4b1d
-- title:
--   Hecke Jacquet: mem unip Rad of entries
-- statement:
--   The Hecke Jacquet construction uses the mem unip Rad of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorJacquetEigenRight.lean#L246-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorJacquetEigenRight.lean#L246-L251

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_da.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriBlockUpperLeviLower
import Definitions.hex_02.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenIsCompactPrincipal
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeFunctionConstantTermVanishSplitPlace
import Definitions.hex_cf.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenRight
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeJacquet
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.HeckeJacquet.mem_unipRad_of_entries {N : ℕ} (d : Fin 2 → ℕ) (hd : ∑ a, d a = N) {g : GL (Fin N) k}
    (h : ∀ i j : Fin N, (g : Matrix (Fin N) (Fin N) k) i j ≠ (1 : Matrix (Fin N) (Fin N) k) i j →
      (i : ℕ) < d 0 ∧ d 0 ≤ (j : ℕ)) :
    g ∈ unipRad k (stdBlocks d hd) := by sorry
