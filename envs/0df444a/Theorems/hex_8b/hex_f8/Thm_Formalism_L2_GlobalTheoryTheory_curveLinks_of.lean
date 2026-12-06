-- Prove2me | Theorems.hex_8b.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_curveLinks_of
-- name    : Formalism.L2.GlobalTheoryTheory.curveLinks_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:26:14.531816+00:00
-- url     : https://prove2.me/theorems/8bf8543f-d9f4-5064-9904-f45688fb363f
-- title:
--   Global Theory Theory: curve Links of
-- statement:
--   The Global Theory Theory construction uses the curve Links of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GlobalReductionOfCompatibleFamily.lean#L100-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GlobalReductionOfCompatibleFamily.lean#L100-L109

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Definitions.hex_61.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GlobalReductionOfCompatibleFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk NumberField
attribute [instance] CurveObj.nf

theorem Formalism.L2.GlobalTheoryTheory.curveLinks_of {eps : ℝ} {Fm : FamP eps} {O : GlobalObjF Fm} {C : ℝ} (hT : GlobalTiesF O) (hK : GlobalChoicesF O)
    (hC : GlobalClaimsF O C) (x : ℝ) (i : Fm.Ix x) :
    (∃ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice (Fm.D x i) (Fm.D x i).host.ccK δ ∧
      OmLink (Fm.D x i) (TaylorLogMetric.tor0 (Fm.D x i) (Fm.D x i).host.ccK δ)) ∧
    ThFree (Fm.D x i) ∧ ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C := by sorry
