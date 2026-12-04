-- Prove2me | Theorems.hex_ae.hex_25.Thm_P2M_Formalism_L2_SG_Pf_ptMat_apply__pv_ca7062b93acc
-- name    : P2M_Formalism_L2_SG_Pf_ptMat_apply__pv_ca7062b93acc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:35.310177+00:00
-- url     : https://prove2.me/theorems/ae25d2d7-f794-5b84-88af-3eeb2be7ae07
-- title:
--   P2 M Formalism L2 SG Pf pt Mat apply  pv ca7062b93acc: P2 M Formalism L2 SG Pf pt Mat apply  pv ca7062b93acc
-- statement:
--   The P2 M Formalism L2 SG Pf pt Mat apply  pv ca7062b93acc construction uses the P2 M Formalism L2 SG Pf pt Mat apply  pv ca7062b93acc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L264-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L264-L267

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] {N : ℕ}

theorem P2M_Formalism_L2_SG_Pf_ptMat_apply__pv_ca7062b93acc (p : Point K N) (a b : Fin N) :
    ptMat p a b = if b.val = pσ p.1 a.val then pv p.1 a.val else 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«ptMat_apply'_pv» := P2M_Formalism_L2_SG_Pf_ptMat_apply__pv_ca7062b93acc
