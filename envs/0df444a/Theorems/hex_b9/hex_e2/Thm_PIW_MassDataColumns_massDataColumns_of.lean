-- Prove2me | Theorems.hex_b9.hex_e2.Thm_PIW_MassDataColumns_massDataColumns_of
-- name    : PIW.MassDataColumns.massDataColumns_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:06:52.672125+00:00
-- url     : https://prove2.me/theorems/b9e26533-97d4-571c-acc1-5b1d350eed22
-- title:
--   Mass Data Columns: mass Data Columns of
-- statement:
--   The Mass Data Columns construction uses the mass Data Columns of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/Development.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/Development.lean#L26-L33

import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_87.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem PIW.MassDataColumns.massDataColumns_of (h1 : ColsDimStep) (h2 : ColsIdxStep) :
    ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
      (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : LocIn (TypX X))
      (A : AnIn), InColumnsAt X hb hK FdN FdN' u u' X0 L A := by sorry
