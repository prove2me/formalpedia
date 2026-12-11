-- Prove2me | Theorems.hex_6c.hex_bf.Thm_GlobalTheory_KerJ_gmap_of_fix
-- name    : GlobalTheory.KerJ.gmap_of_fix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:40:39.388873+00:00
-- url     : https://prove2.me/theorems/6cbfa5f1-846d-5db1-93a9-e64e8b228a34
-- title:
--   Ker J: gmap of fix
-- statement:
--   The Ker J construction uses the gmap of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClassSumTermLawStabiliserTarget.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ClassSumTermLawStabiliserTarget.lean#L14-L17

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsPin
import Definitions.hex_af.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiEntryStab
import Definitions.hex_f7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiCpl1Stab
import Definitions.hex_04.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelLawOfFiniteDatumLawStatement
import Definitions.hex_2c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawTopLevelStabilizerStatement
import Definitions.hex_ae.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumInvariantCBHomTwistPrimesStatement
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassSumTermLawStabiliserTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
open GlobalTheory GlobalTheory.KerJ

theorem GlobalTheory.KerJ.gmap_of_fix {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} {Λ : LevFam X.E X.K n SG}
    {Θ : LevQFam X.E X.K n Q} (a : FrmG Λ Θ) (p : DecoF X.E n ST SG Q) (h : a • p = p) :
    gmap a.1.1 p.deco.1.N = p.deco.1.N := by sorry
