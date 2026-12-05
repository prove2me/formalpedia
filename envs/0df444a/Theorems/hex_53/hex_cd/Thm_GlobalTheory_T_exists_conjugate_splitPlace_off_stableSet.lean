-- Prove2me | Theorems.hex_53.hex_cd.Thm_GlobalTheory_T_exists_conjugate_splitPlace_off_stableSet
-- name    : GlobalTheory.T.exists_conjugate_splitPlace_off_stableSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:31:14.513912+00:00
-- url     : https://prove2.me/theorems/53cd2caf-3fcd-552b-b32a-e85e24c7d224
-- title:
--   T: exists conjugate split Place off stable Set
-- statement:
--   The T construction uses the exists conjugate split Place off stable Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateSplitPlaceOffStableSetStatement.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateSplitPlaceOffStableSetStatement.lean#L10-L17

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSet
import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_e7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw Formalism.IndefR.NX
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_conjugate_splitPlace_off_stableSet : ∀ (D : D7) (S0 : Finset (PlE D.host)) (Sb : Finset (Formalism.L2.DIV.Pl D.host.E)) (P : PlE D.host),
    (∀ P1 P2, P1 ∈ S0 → IsConjPl D.host P1 P2 → P2 ∈ S0) → placesOver D.host.E 2 ⊆ (S0 : Set (PlE D.host)) →
    (∀ Q ∈ Sb, Q ∈ S0) → IsSplitPl D.host P → P ∉ S0 →
    ∃ P' : PlE D.host, IsConjPl D.host P P' ∧ IsSplitPl D.host P' ∧ P' ∉ S0 ∧
      Formalism.IndefR.Bridge.SplitOff P (Sb : Set (Formalism.L2.DIV.Pl D.host.E)) ∧
      Formalism.IndefR.Bridge.SplitOff P' (Sb : Set (Formalism.L2.DIV.Pl D.host.E)) ∧
      ((2 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal ∧ ((2 : ℕ) : 𝓞 D.host.E) ∉ P'.asIdeal := by sorry
