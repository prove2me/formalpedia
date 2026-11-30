-- Prove2me | Theorems.hex_84.hex_57.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_exists_aut_prim
-- name    : Formalism.MainNotions.N.Ln34.CrystallineExponents.exists_aut_prim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:59:07.611464+00:00
-- url     : https://prove2.me/theorems/8457b09e-f479-559a-8e75-1f4f88cfe664
-- title:
--   Crystalline Exponents: exists aut prim
-- statement:
--   The Crystalline Exponents construction uses the exists aut prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsAutPrim.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsAutPrim.lean#L12-L45

import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_eb.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsAutPrim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln34.CrystallineExponents.exists_aut_prim (K : FinExt l) {z z' : Om l} (hz : IsPrimitiveRoot z l)
    (hz' : IsPrimitiveRoot z' l) : ∃ g : Om l ≃ₐ[↥(K0 K)] Om l, g z = z' := by sorry
