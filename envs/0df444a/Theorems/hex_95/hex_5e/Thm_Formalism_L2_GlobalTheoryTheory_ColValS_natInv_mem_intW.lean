-- Prove2me | Theorems.hex_95.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_natInv_mem_intW
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.natInv_mem_intW
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:36:10.135488+00:00
-- url     : https://prove2.me/theorems/955e5a42-1e93-57f4-81d0-666dd549668f
-- title:
--   Col Val S: nat Inv mem int W
-- statement:
--   The Col Val S construction uses the nat Inv mem int W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NatInvMemIntW.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NatInvMemIntW.lean#L102-L107

import Definitions.hex_ea.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_ColValOfTiedSOfFin
import Definitions.hex_2c.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_ColMemOfIsLocBasis
import Definitions.hex_a9.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_NatInvMemIntW
import Theorems.hex_66.hex_67.Thm_PI_UnitaryGroupMassFormula_UJClassMass_resChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {u : D.what₂.Word} (B : ColBase D u)

theorem Formalism.L2.GlobalTheoryTheory.ColValS.natInv_mem_intW (w : D.what₂.places.Pl) (t : ℕ) (ht : ¬ D.what₂.places.resChar w ∣ t) :
    ((t : D.what₂.LL))⁻¹ ∈ intW D.what₂.places w := by sorry
