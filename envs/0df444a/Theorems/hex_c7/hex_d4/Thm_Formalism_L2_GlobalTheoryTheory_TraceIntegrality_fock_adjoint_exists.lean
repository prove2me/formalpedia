-- Prove2me | Theorems.hex_c7.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_adjoint_exists
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fock_adjoint_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:28:53.724264+00:00
-- url     : https://prove2.me/theorems/c7d45e09-07f6-5dcb-a253-de2dc372a2ac
-- title:
--   Trace Integrality: fock adjoint exists
-- statement:
--   The Trace Integrality construction uses the fock adjoint exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockSelfImEqZero.lean#L152-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockSelfImEqZero.lean#L152-L179

import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fock_adjoint_exists {κ ι : Type} (V : Submodule ℂ (MvPolynomial κ ℂ)) [FiniteDimensional ℂ V]
    (j : V →ₗ[ℂ] MvPolynomial ι ℂ) :
    ∃ P : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial κ ℂ,
      (∀ F, P F ∈ V) ∧ ∀ F (v : V), fockF (P F) (v : MvPolynomial κ ℂ) = fockF F (j v) := by sorry
