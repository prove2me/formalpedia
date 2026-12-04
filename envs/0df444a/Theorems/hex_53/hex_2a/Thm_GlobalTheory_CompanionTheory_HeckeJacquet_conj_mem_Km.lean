-- Prove2me | Theorems.hex_53.hex_2a.Thm_GlobalTheory_CompanionTheory_HeckeJacquet_conj_mem_Km
-- name    : GlobalTheory.CompanionTheory.HeckeJacquet.conj_mem_Km
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:14:10.139799+00:00
-- url     : https://prove2.me/theorems/532a1788-342b-5d44-a815-98c5277c5a25
-- title:
--   Hecke Jacquet: conj mem Km
-- statement:
--   The Hecke Jacquet construction uses the conj mem Km property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorJacquetEigenRight.lean#L205-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeOperatorJacquetEigenRight.lean#L205-L244

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_da.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriBlockUpperLeviLower
import Definitions.hex_02.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenIsCompactPrincipal
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeFunctionConstantTermVanishSplitPlace
import Definitions.hex_cf.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenRight
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompanionTheory.HeckeJacquet.conj_mem_Km {N m : ℕ} (hm : 1 ≤ m) (a : ℕ) {z : GL (Fin N) k} (hz : z ∈ Zls.Km k N m)
    (h0 : ∀ i j : Fin N, (i : ℕ) < a → a ≤ (j : ℕ) → (z : Matrix (Fin N) (Fin N) k) i j = 0) :
    (Zls.diagPow k N (Zls.omegaVec N a))⁻¹ * z * Zls.diagPow k N (Zls.omegaVec N a) ∈
      Zls.Km k N m := by sorry
