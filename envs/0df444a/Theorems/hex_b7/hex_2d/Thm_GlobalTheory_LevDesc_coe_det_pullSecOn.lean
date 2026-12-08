-- Prove2me | Theorems.hex_b7.hex_2d.Thm_GlobalTheory_LevDesc_coe_det_pullSecOn
-- name    : GlobalTheory.LevDesc.coe_det_pullSecOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:43:57.948928+00:00
-- url     : https://prove2.me/theorems/b72d6bfa-aea1-54ea-ab2e-fa581d69261d
-- title:
--   Lev Desc: coe det pull Sec On
-- statement:
--   The Lev Desc construction uses the coe det pull Sec On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemLevEigenIffTransl.lean#L188-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemLevEigenIffTransl.lean#L188-L192

import Mathlib
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCoprimeOfNatCast
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_eb.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LiftedCharacterResidue
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.LevDesc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.AllWt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.FormTies (levFull)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} (Xo : Moduli Dw l) (c : Coeff l) (S : Subgroup (LevelAut Dw l))
variable {Xo c S}
variable (hpq : 1 ≤ Dw.p + Dw.q) (hA : l.A.Coprime l.M)
include hpq hA

theorem GlobalTheory.LevDesc.coe_det_pullSecOn [DecidableEq S] (u : secRing Xo c) :
    ((groupMat (pullSecOn Xo c S hpq hA) u).det : Rul Xo c) = levDet Xo c S u := by sorry
