-- Prove2me | Theorems.hex_73.hex_08.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_zero_of_group_action_zero
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.zero_of_group_action_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:32:56.044043+00:00
-- url     : https://prove2.me/theorems/73081c8c-2af5-4c6f-b280-34b8f946b07f
-- title:
--   Local Lattice Bases: zero of group action zero
-- statement:
--   The Local Lattice Bases construction uses the zero of group action zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedLatticeOfRankSlopeLength.lean#L158-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedLatticeOfRankSlopeLength.lean#L158-L180

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_8f.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CoordMapInjective
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.zero_of_group_action_zero [Fact (D.mem u).A.T.Prime] (Tf : FormsTied D u) (hE : DiamondElementsExist Tf)
    (g : (D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) : ∀ (c : (D.mem u).C.cls 0) (φ : (D.mem u).A.Mu0),
    ((t2xRho Tf hE g φ : (D.mem u).A.Mu0) : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) c = 0 →
    (φ : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) (t2xAc Tf hE g c) = 0 := by sorry
