-- Prove2me | Theorems.hex_76.hex_ce.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_ioD_chain
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ColF.ioD_chain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T08:20:30.199802+00:00
-- url     : https://prove2.me/theorems/76ce60cf-05c0-5140-9dba-73deac621609
-- title:
--   Col F: io D chain
-- statement:
--   The Col F construction uses the io D chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDChain.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDChain.lean#L20-L26

import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O]
  {β : GlobalTheory X} (j : Fin (numSeg X.TT)) (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ)

theorem Formalism.MainNotions.ColumnSystems.Pf.ColF.ioD_chain (a : Fin (2 * segS X.TT j + 1)) (b : Fin X.m) :
    ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (MvPolynomial.X (a, b))) =
      monomial (Finsupp.single (phiS X j (a.succ, Fin.natAdd 1 b)) (PS X j a.succ)) 1 := by sorry
