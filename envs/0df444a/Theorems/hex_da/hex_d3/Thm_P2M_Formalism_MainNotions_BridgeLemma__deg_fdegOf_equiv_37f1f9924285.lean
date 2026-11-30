-- Prove2me | Theorems.hex_da.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_equiv_37f1f9924285
-- name    : P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_equiv_37f1f9924285
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:21.892662+00:00
-- url     : https://prove2.me/theorems/dad345a4-570d-526a-a17f-e709bc4a6de0
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of equiv 37f1f9924285: P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of equiv 37f1f9924285
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of equiv 37f1f9924285 construction uses the P2 M Formalism Main Notions Bridge Lemma  deg fdeg Of equiv 37f1f9924285 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DegIsFdegCayley.lean#L40-L49

import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_fd.hex_75.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegIsFdegCayley
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory
open scoped InnerProductSpace ENNReal Matrix
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_equiv_37f1f9924285 {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (m : Measure (Formalism.REAL.UJ ε)) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')) (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ g ∈ UJset ε, ∀ x, U (σ g x) = σ' g (U x)) (v : H) : fdegOf m σ v = fdegOf m σ' (U v) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«deg_fdegOf_equiv» := P2M_Formalism_MainNotions_BridgeLemma__deg_fdegOf_equiv_37f1f9924285
