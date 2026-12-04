-- Prove2me | Theorems.hex_da.hex_0f.Thm_UpperTheory_V_Loc_R0_sum_inc_pr
-- name    : UpperTheory.V.Loc.R0.sum_inc_pr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:49:22.583117+00:00
-- url     : https://prove2.me/theorems/da0fd883-ae0d-59f6-8a5b-eea2cdae4f82
-- title:
--   R0: sum inc pr
-- statement:
--   The R0 construction uses the sum inc pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemFilDDiag.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MemFilDDiag.lean#L109-L113

import Definitions.hex_e6.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemGKBot
import Definitions.hex_a1.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemFilDDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {l : ℕ} [Fact l.Prime]
variable {G A : Type} [Group G] [CommRing A] [Algebra ℚ_[l] A] {n : ℕ}
variable {B : Type} [AddCommGroup B] [Module ℚ_[l] B]

theorem UpperTheory.V.Loc.R0.sum_inc_pr (y : (Fin n → A) ⊗[ℚ_[l]] B) : ∑ a, inc l B a (pr l B a y) = y := by sorry
