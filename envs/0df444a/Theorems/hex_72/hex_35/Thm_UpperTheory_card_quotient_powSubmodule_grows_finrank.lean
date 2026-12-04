-- Prove2me | Theorems.hex_72.hex_35.Thm_UpperTheory_card_quotient_powSubmodule_grows_finrank
-- name    : UpperTheory.card_quotient_powSubmodule_grows_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:30.650011+00:00
-- url     : https://prove2.me/theorems/72350a90-0821-5834-8310-238571cbfffd
-- title:
--   Upper Theory: card quotient pow Submodule grows finrank
-- statement:
--   The Upper Theory construction uses the card quotient pow Submodule grows finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/CardQuotientPowSubmoduleGrowsFinrank.lean#L62-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/CardQuotientPowSubmoduleGrowsFinrank.lean#L62-L126

import Definitions.hex_7d.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateDefs
import Definitions.hex_a6.hex_42.Def_ReciprocityTheory_GroupCohomology_ImportsAlt
import Definitions.hex_6f.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CardQuotientPowSubmoduleGrowsFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology

theorem UpperTheory.card_quotient_powSubmodule_grows_finrank :
    ∀ (l : ℕ) [Fact l.Prime] (N : Type) [AddCommGroup N] [Module ℤ_[l] N] [Module.Finite ℤ_[l] N], Grows l (fun m => Nat.card (N ⧸ lSub l N m)) (finrank ℤ_[l] N) := by sorry
