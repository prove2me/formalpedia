-- Prove2me | Theorems.hex_8b.hex_94.Thm_P2M_Formalism_MainNotions_BridgeLemma__deg_set_bound_8b1c777f9485
-- name    : P2M_Formalism_MainNotions_BridgeLemma__deg_set_bound_8b1c777f9485
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:59:43.98005+00:00
-- url     : https://prove2.me/theorems/8b94de21-e5ca-5ce9-8cd6-7dfa73549060
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  deg set bound 8b1c777f9485: P2 M Formalism Main Notions Bridge Lemma  deg set bound 8b1c777f9485
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  deg set bound 8b1c777f9485 construction uses the P2 M Formalism Main Notions Bridge Lemma  deg set bound 8b1c777f9485 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyStatementOfAbsAndVandermonde.lean#L82-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyStatementOfAbsAndVandermonde.lean#L82-L105

import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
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
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory

theorem P2M_Formalism_MainNotions_BridgeLemma__deg_set_bound_8b1c777f9485 {N : ℕ} {μ : Fin N → ℝ} (hμ : IsHCParam μ) : ∀ I : Finset (Fin N), IsHCParam (μ + epsI I) →
    ((N : ℝ) ^ I.card)⁻¹ ≤ fdegHC (μ + epsI I) / fdegHC μ ∧ fdegHC (μ + epsI I) / fdegHC μ ≤ (N : ℝ) ^ I.card := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«deg_set_bound» := P2M_Formalism_MainNotions_BridgeLemma__deg_set_bound_8b1c777f9485
