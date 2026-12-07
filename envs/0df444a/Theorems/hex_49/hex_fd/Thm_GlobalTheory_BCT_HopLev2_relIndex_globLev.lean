-- Prove2me | Theorems.hex_49.hex_fd.Thm_GlobalTheory_BCT_HopLev2_relIndex_globLev
-- name    : GlobalTheory.BCT.HopLev2.relIndex_globLev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:34.634608+00:00
-- url     : https://prove2.me/theorems/49fd65db-e990-5782-b48f-fd4057ca02e6
-- title:
--   Hop Lev2: rel Index glob Lev
-- statement:
--   The Hop Lev2 construction uses the rel Index glob Lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeOperatorLevelIndicatorEqInvIndex.lean#L97-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeOperatorLevelIndicatorEqInvIndex.lean#L97-L140

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUn
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointOfLocalFamily
import Definitions.hex_c5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteAdelicUnitaryComponentMemIntegra
import Definitions.hex_9a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeOperatorLevelIndicatorEqInvIndex
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.HopLev2
open GlobalTheory.BCT.HopLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.HopLev2.relIndex_globLev (hU : Unr E) (S : Set (Pl E)) (hS : IsSection S) (K' : ∀ w : Pl E, Subgroup (UL n w))
    (hle : ∀ w, K' w ≤ KL n w) (hK : ∀ᶠ w in cofinite, K' w = KL n w) :
    (((globLev S K').relIndex (globLev S (KL n)) : ℕ) : ℂ) = ∏ᶠ w ∈ S, (((K' w).relIndex (KL n w) : ℕ) : ℂ) := by sorry
