-- Prove2me | Theorems.hex_c7.hex_bb.Thm_Formalism_L2_Col_finTypRep_inj
-- name    : Formalism.L2.Col.finTypRep_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:42:39.971714+00:00
-- url     : https://prove2.me/theorems/c7bb791b-2c8f-5b8a-9125-a67af1fc4401
-- title:
--   Col: fin Typ Rep inj
-- statement:
--   The Col construction uses the fin Typ Rep inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtRowRep.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtRowRep.lean#L24-L27

import Definitions.hex_fc.hex_8f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsFinTyp
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_c7.hex_7d.Def_Formalism_LocalToGlobal_Columns_MtRowRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Col
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem Formalism.L2.Col.finTypRep_inj {Occ : Set (NG.FinTyp L n)} {c c' : FinTypCls Occ}
    (h : (finTypRep Occ c).Iso (finTypRep Occ c')) : c = c' := by sorry
