-- Prove2me | Theorems.hex_a3.hex_78.Thm_P2M_Formalism_L2_SG_Pf_Coef_repL_spec__7e55158d007d
-- name    : P2M_Formalism_L2_SG_Pf_Coef_repL_spec__7e55158d007d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:41.987283+00:00
-- url     : https://prove2.me/theorems/a37811fc-53b9-5b2e-ad8c-093949dc09c9
-- title:
--   P2 M Formalism L2 SG Pf Coef rep L spec  7e55158d007d: P2 M Formalism L2 SG Pf Coef rep L spec  7e55158d007d
-- statement:
--   The P2 M Formalism L2 SG Pf Coef rep L spec  7e55158d007d construction uses the P2 M Formalism L2 SG Pf Coef rep L spec  7e55158d007d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefCut.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefCut.lean#L52-L55

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_94.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}

theorem P2M_Formalism_L2_SG_Pf_Coef_repL_spec__7e55158d007d {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)} {O : Set (MatP D p)}
    (h : IsLCls M δ T T' p w O) :
    IntP M p (repL M δ T T' p w O) ∧ InOrbP δ T T' p w (repL M δ T T' p w O) ∧ O = kkOrb M p (repL M δ T T' p w O) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Coef».«repL_spec'» := P2M_Formalism_L2_SG_Pf_Coef_repL_spec__7e55158d007d
