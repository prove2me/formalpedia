-- Prove2me | Theorems.hex_9a.hex_81.Thm_GlobalTheory_StdMassLower_isLattice_std
-- name    : GlobalTheory.StdMassLower.isLattice_std
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:11:23.186129+00:00
-- url     : https://prove2.me/theorems/9a81078e-a5dd-59d6-b5ec-d97f29fd9536
-- title:
--   Std Mass Lower: is Lattice std
-- statement:
--   The Std Mass Lower construction uses the is Lattice std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfNormLtOne.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfNormLtOne.lean#L71-L78

import Mathlib
import Definitions.hex_02.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeLower
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNormLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts GlobalTheory.BlockSizes
open GlobalTheory GlobalTheory.StdMassLower
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.StdMassLower.isLattice_std (n : ℕ) : Submodule.IsLattice E (Formalism.MainNotions.StandardLattice.stdLat E n) := by sorry
