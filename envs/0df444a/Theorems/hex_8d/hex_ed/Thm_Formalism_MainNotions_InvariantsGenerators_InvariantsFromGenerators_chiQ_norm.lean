-- Prove2me | Theorems.hex_8d.hex_ed.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_chiQ_norm
-- name    : Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.chiQ_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:45:22.973139+00:00
-- url     : https://prove2.me/theorems/8dedb587-02e6-5314-b299-a7c04d5cea41
-- title:
--   Invariants From Generators: chi Q norm
-- statement:
--   The Invariants From Generators construction uses the chi Q norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormOfVOne.lean#L19-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NormOfVOne.lean#L19-L50

import Mathlib
import Definitions.hex_fd.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_T2SpaceLatticeVOfGoodSituation
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_b7.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormOfVOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation Topology Filter
variable {l : ℕ} [hl : Fact l.Prime]

theorem Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.chiQ_norm (P : LocPrime l) (h : GQ l) : ‖(P.χQ h : ℚ_[l])‖ = 1 := by sorry
