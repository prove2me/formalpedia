-- Prove2me | Theorems.hex_bc.hex_2f.Thm_GlobalTheory_ConjAvg_isHecke_sum
-- name    : GlobalTheory.ConjAvg.isHecke_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:14:29.707594+00:00
-- url     : https://prove2.me/theorems/bc2fad7e-1678-5c00-b024-097ccfcccb25
-- title:
--   Conj Avg: is Hecke sum
-- statement:
--   The Conj Avg construction uses the is Hecke sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOfNotFinite.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOfNotFinite.lean#L85-L89

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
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
open GlobalTheory GlobalTheory.ConjAvg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.ConjAvg.isHecke_sum {K' : Subgroup G} {ι : Type} (s : Finset ι) (φ : ι → G → ℂ) (hφ : ∀ i, IsHecke K' (φ i)) :
    IsHecke K' (∑ i ∈ s, φ i) := by sorry
