-- Prove2me | Theorems.hex_63.hex_b1.Thm_GlobalTheory_Cyc_PhiFree_coeff_phi_sub_expand_mem
-- name    : GlobalTheory.Cyc.PhiFree.coeff_phi_sub_expand_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:39.372987+00:00
-- url     : https://prove2.me/theorems/63b17a61-0448-5ad0-a7a4-e46e99dadfa5
-- title:
--   Phi Free: coeff phi sub expand mem
-- statement:
--   The Phi Free construction uses the coeff phi sub expand mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiFree.lean#L93-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiFree.lean#L93-L115

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPolynomialSubMem
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.PhiFree
open PowerSeries
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O]

theorem GlobalTheory.Cyc.PhiFree.coeff_phi_sub_expand_mem (J : Ideal O) (hl : (l : O) ∈ J) (z : O⟦X⟧) (k : ℕ) :
    coeff k (phi l O z - expand l (Fact.out : l.Prime).ne_zero z) ∈ J := by sorry
