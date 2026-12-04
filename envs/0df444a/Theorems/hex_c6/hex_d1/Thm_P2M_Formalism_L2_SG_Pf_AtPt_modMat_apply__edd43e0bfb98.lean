-- Prove2me | Theorems.hex_c6.hex_d1.Thm_P2M_Formalism_L2_SG_Pf_AtPt_modMat_apply__edd43e0bfb98
-- name    : P2M_Formalism_L2_SG_Pf_AtPt_modMat_apply__edd43e0bfb98
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:47:50.229986+00:00
-- url     : https://prove2.me/theorems/c6d15d9d-ca38-5f43-b133-fe6729eea869
-- title:
--   P2 M Formalism L2 SG Pf At Pt mod Mat apply  edd43e0bfb98: P2 M Formalism L2 SG Pf At Pt mod Mat apply  edd43e0bfb98
-- statement:
--   The P2 M Formalism L2 SG Pf At Pt mod Mat apply  edd43e0bfb98 construction uses the P2 M Formalism L2 SG Pf At Pt mod Mat apply  edd43e0bfb98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L445-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L445-L451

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

theorem P2M_Formalism_L2_SG_Pf_AtPt_modMat_apply__edd43e0bfb98 (δ : ∀ p, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1))
    (a b : Fin (D.R.rS + 1)) :
    modMat δ T T' p w a b = if b = sgF w a then
      blkMod δ T T' p (1 + pSt w.1 a.val) (pSz w.1 a.val) (pTau w.1 a.val) else 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«AtPt».«modMat_apply'» := P2M_Formalism_L2_SG_Pf_AtPt_modMat_apply__edd43e0bfb98
