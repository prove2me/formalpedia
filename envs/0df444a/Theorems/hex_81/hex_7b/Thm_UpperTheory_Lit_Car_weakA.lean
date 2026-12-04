-- Prove2me | Theorems.hex_81.hex_7b.Thm_UpperTheory_Lit_Car_weakA
-- name    : UpperTheory.Lit.Car.weakA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:33:36.317181+00:00
-- url     : https://prove2.me/theorems/817b3950-ffe1-53f6-adf2-3c4f617ea337
-- title:
--   Car: weak A
-- statement:
--   The Car construction uses the weak A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/CuspOfCq.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/CuspOfCq.lean#L45-L46

import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_c9.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PstAndWdAtOfIsRegAlg_127de3d2cd85db43
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_0a.hex_8e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_CuspOfCq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car

theorem UpperTheory.Lit.Car.weakA {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    (h : Formalism.MainNotions.SumRepresentations.At.exists_galois_rep_local_global_compatible N A) : GaloisRepresentationsWeak N A := by sorry
