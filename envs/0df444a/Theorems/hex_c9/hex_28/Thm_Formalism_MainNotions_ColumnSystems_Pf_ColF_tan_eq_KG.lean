-- Prove2me | Theorems.hex_c9.hex_28.Thm_Formalism_MainNotions_ColumnSystems_Pf_ColF_tan_eq_KG
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ColF.tan_eq_KG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:40:30.086255+00:00
-- url     : https://prove2.me/theorems/c928bb4e-7b49-524d-9508-a033f94c452b
-- title:
--   Col F: tan eq KG
-- statement:
--   The Col F construction uses the tan eq KG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDChain.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDChain.lean#L63-L68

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

theorem Formalism.MainNotions.ColumnSystems.Pf.ColF.tan_eq_KG (c : ℤ) (J : Finset (Fin X.m)) :
    ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (Kcol (KK O) ka c (2 * segS X.TT j + 1) J)) =
      KG c (hsOf ka c) (fun a b => ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _)
        (xOf (KK O) (2 * segS X.TT j + 1) X.m a b))) (2 * segS X.TT j + 1) J := by sorry
