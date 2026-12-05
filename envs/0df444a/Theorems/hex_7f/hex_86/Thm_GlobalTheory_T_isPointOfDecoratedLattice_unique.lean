-- Prove2me | Theorems.hex_7f.hex_86.Thm_GlobalTheory_T_isPointOfDecoratedLattice_unique
-- name    : GlobalTheory.T.isPointOfDecoratedLattice_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:39:15.765235+00:00
-- url     : https://prove2.me/theorems/7f86c65f-270f-5cd4-bbe6-4ee4cc25c697
-- title:
--   T: is Point Of Decorated Lattice unique
-- statement:
--   The T construction uses the is Point Of Decorated Lattice unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsPointOfDecoratedLatticeUniqueStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsPointOfDecoratedLatticeUniqueStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUnique
import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPointOfDecoratedLattice_unique : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))} (g : GL (Fin n) (Formalism.L2.DIV.AfE F E)) (p p' : Formalism.L2.Col.DecoF E n ST SG Q), GlobalTheory.Mem.Col2.IsPtOf hc g p → GlobalTheory.Mem.Col2.IsPtOf hc g p' → p = p' := by sorry
