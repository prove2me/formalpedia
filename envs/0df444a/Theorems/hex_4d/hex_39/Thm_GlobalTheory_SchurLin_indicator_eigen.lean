-- Prove2me | Theorems.hex_4d.hex_39.Thm_GlobalTheory_SchurLin_indicator_eigen
-- name    : GlobalTheory.SchurLin.indicator_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:29.615735+00:00
-- url     : https://prove2.me/theorems/4d394a1d-8e90-5785-aa27-7dcb3f515c04
-- title:
--   Schur Lin: indicator eigen
-- statement:
--   The Schur Lin construction uses the indicator eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveHomogeneousOperatorLinear.lean#L127-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveHomogeneousOperatorLinear.lean#L127-L165

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Filter Topology
open GlobalTheory GlobalTheory.SchurLin
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable (A : (V → ℂ) → V → ℂ)

theorem GlobalTheory.SchurLin.indicator_eigen
    (htr : ∀ Z : V, ∀ f ∈ SB V, A (fun Y => f (Y + Z)) = fun Y => A f (Y + Z))
    (χ : V → V → ℂ)
    (hmul : ∀ Z : V, ∀ f ∈ SB V, A (fun Y => χ Z Y * f Y) = fun Y => χ Z Y * A f Y)
    (U : AddSubgroup V) (ho : IsOpen (U : Set V)) (hc : IsCompact (U : Set V))
    (hsep : ∀ Y ∉ U, ∃ Z, χ Z Y ≠ 1 ∧ ∀ u ∈ U, χ Z u = 1) :
    A ((U : Set V).indicator 1) = A ((U : Set V).indicator 1) 0 • (U : Set V).indicator 1 := by sorry
