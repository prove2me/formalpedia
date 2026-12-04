-- Prove2me | Theorems.hex_7b.hex_6e.Thm_P2M_Formalism_L2_SG_Pf_AtPt_cell_decomp__319bfa2f931c
-- name    : P2M_Formalism_L2_SG_Pf_AtPt_cell_decomp__319bfa2f931c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:03.04327+00:00
-- url     : https://prove2.me/theorems/7b6ef858-8935-5e26-be31-fd1b2468a10e
-- title:
--   P2 M Formalism L2 SG Pf At Pt cell decomp  319bfa2f931c: P2 M Formalism L2 SG Pf At Pt cell decomp  319bfa2f931c
-- statement:
--   The P2 M Formalism L2 SG Pf At Pt cell decomp  319bfa2f931c construction uses the P2 M Formalism L2 SG Pf At Pt cell decomp  319bfa2f931c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L476-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L476-L483

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_L2_SG_Pf_AtPt_cell_decomp__319bfa2f931c {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
    (w : Point D.host.E (D.R.rS + 1)) (hcell : IsInCell (ZhatOM (ZhatL F F')) w) :
    ∃ L U : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E, IsLo L ∧ IsUp U ∧
      ZhatL F F' * Sg D.host.E D.R.rS = L * ptMat w * U := by sorry

alias «Formalism».«L2».«SG».«Pf».«AtPt».«cell_decomp'» := P2M_Formalism_L2_SG_Pf_AtPt_cell_decomp__319bfa2f931c
