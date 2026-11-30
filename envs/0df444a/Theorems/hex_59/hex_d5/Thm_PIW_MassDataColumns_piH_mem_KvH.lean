-- Prove2me | Theorems.hex_59.hex_d5.Thm_PIW_MassDataColumns_piH_mem_KvH
-- name    : PIW.MassDataColumns.piH_mem_KvH
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:07:06.536154+00:00
-- url     : https://prove2.me/theorems/59d56d78-2ed8-56e0-9afb-e74e335b2727
-- title:
--   Mass Data Columns: pi H mem Kv H
-- statement:
--   The Mass Data Columns construction uses the pi H mem Kv H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxProd.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxProd.lean#L13-L19

import Definitions.hex_ac.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCount
import Definitions.hex_de.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxAbs
import Definitions.hex_01.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxProd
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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
variable {D : D7}

theorem PIW.MassDataColumns.piH_mem_KvH (X : HidaSetting D) (u : D.what₂.Word) (v : HeightOneSpectrum (𝓞 X.B.I.F))
    (z : Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) (hz : z ∈ KHg X u) :
    piH X u v z ∈ KvH X u v := by sorry
