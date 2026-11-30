-- Prove2me | Theorems.hex_b9.hex_5c.Thm_Formalism_MainNotions_N_Ln34_framepf_serMul_sum
-- name    : Formalism.MainNotions.N.Ln34.framepf_serMul_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:28:47.339896+00:00
-- url     : https://prove2.me/theorems/b95c4bcc-b7ee-5167-bc72-b80f933e81b4
-- title:
--   Ln34: framepf ser Mul sum
-- statement:
--   The Ln34 construction uses the framepf ser Mul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLocC.lean#L58-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfLocC.lean#L58-L72

import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_e2.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfLocC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {LL V : Type} [Field LL] [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.N.Ln34.framepf_serMul_sum {ι : Type} [Fintype ι] (g : PowerSeries LL) (f : ι → PowerSeries LL)
    (d : ι → V) (i : ℤ) :
    serMul g (fun k => ∑ j, serC (f j) (d j) k) i = ∑ j, serC (g * f j) (d j) i := by sorry
