-- Prove2me | Theorems.hex_ca.hex_b1.Thm_GlobalTheory_InertNbr_resI_eq_zero
-- name    : GlobalTheory.InertNbr.resI_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:15:54.693508+00:00
-- url     : https://prove2.me/theorems/cab15dde-b98f-5ce1-9413-e35e5e0c1dd5
-- title:
--   Inert Nbr: res I eq zero
-- statement:
--   The Inert Nbr construction uses the res I eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L149-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L149-L153

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
omit [StarRing E]

theorem GlobalTheory.InertNbr.resI_eq_zero (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥) (t : Formalism.L2.Herm.intAf F E) : resI F J hJ t = 0 ↔ t ∈ idS F J := by sorry
