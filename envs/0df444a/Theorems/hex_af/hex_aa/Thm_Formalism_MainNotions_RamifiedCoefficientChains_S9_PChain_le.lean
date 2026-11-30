-- Prove2me | Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.PChain.le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:14:04.995203+00:00
-- url     : https://prove2.me/theorems/afaae399-551a-50fa-bf06-b20d09046df9
-- title:
--   PChain: le
-- statement:
--   The PChain construction uses the le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L40-L49

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.PChain.le {lenO : ℕ∞} {m : ℕ} {c : ℝ} {A B : Submodule O FF} {ng nl : ℕ}
    (h : PChain lenO m c A B ng nl) : B ≤ A := by sorry
