-- Prove2me | Theorems.hex_aa.hex_e3.Thm_GlobalTheory_T_reversed_flag_local_height_log_formula
-- name    : GlobalTheory.T.reversed_flag_local_height_log_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:38:12.24494+00:00
-- url     : https://prove2.me/theorems/aae313cd-63a5-55f3-93c8-fbfc29469ba3
-- title:
--   T: reversed flag local height log formula
-- statement:
--   The T construction uses the reversed flag local height log formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReversedFlagLocalHeightLogFormulaStatement.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReversedFlagLocalHeightLogFormulaStatement.lean#L8-L15

import Mathlib
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Mathlib
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormulaStatement
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reversed_flag_local_height_log_formula : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F} {g N : ℕ} (h : N = g + g)
    (A B : Fin g → Adl C Y) (p : ℕ),
    (∀ k x, UnitAt x (genAt (B k).D x * genAt (A (Fin.rev k)).D x)) →
    (∀ k v, resP v = p → ∀ (e : Ext v) (y : AlgPt Y), (B k).lg v e y = -(A (Fin.rev k)).lg v e y +
      Real.log (e.w (GlobalTheory.TrueGeo.valAt y.1 (genAt (B k).D (below y.1) * genAt (A (Fin.rev k)).D (below y.1))))) →
    HalfFlag A p →
    LocFlag (fun i : Fin N => Sum.elim A B (finSumFinEquiv.symm (finCongr h i))) p := by sorry
