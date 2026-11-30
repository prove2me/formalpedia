-- Prove2me | Theorems.hex_c1.hex_84.Thm_GlobalTheory_ClassScalarCompare_mem_conjLat
-- name    : GlobalTheory.ClassScalarCompare.mem_conjLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:10:26.639199+00:00
-- url     : https://prove2.me/theorems/c1846a58-ab03-5617-a620-8cfd9ab28ea2
-- title:
--   Class Scalar Compare: mem conj Lat
-- statement:
--   The Class Scalar Compare construction uses the mem conj Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/NotIsOfFinOrderUnitQuot.lean#L119-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/NotIsOfFinOrderUnitQuot.lean#L119-L120

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_fa.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_DeterminantCharacterIdentity
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ClassScalarCompare
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.AdelicNormWeight GlobalTheory.IndefiniteRowSideFullHecke.DeterminantCharacterIdentity MvPolynomial
open scoped nonZeroDivisors Classical TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {n : ℕ}

theorem GlobalTheory.ClassScalarCompare.mem_conjLat {L : Submodule (𝓞 E) (Fin n → E)} {v : Fin n → E} :
    v ∈ (conjLat L).La ↔ (fun j => IsCMField.complexConj E (v j)) ∈ L := by sorry
