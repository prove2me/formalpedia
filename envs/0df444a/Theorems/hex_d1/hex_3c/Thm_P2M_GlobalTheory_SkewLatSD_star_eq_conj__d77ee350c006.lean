-- Prove2me | Theorems.hex_d1.hex_3c.Thm_P2M_GlobalTheory_SkewLatSD_star_eq_conj__d77ee350c006
-- name    : P2M_GlobalTheory_SkewLatSD_star_eq_conj__d77ee350c006
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:50.270386+00:00
-- url     : https://prove2.me/theorems/d13c9c58-ba58-562c-95cb-37d5afbe9fb8
-- title:
--   P2 M Global Theory Skew Lat SD star eq conj  d77ee350c006: P2 M Global Theory Skew Lat SD star eq conj  d77ee350c006
-- statement:
--   The P2 M Global Theory Skew Lat SD star eq conj  d77ee350c006 construction uses the P2 M Global Theory Skew Lat SD star eq conj  d77ee350c006 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualSkewIdealLatticeIsSelfDual.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualSkewIdealLatticeIsSelfDual.lean#L19-L22

import Mathlib
import Definitions.hex_e8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInert
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_92.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewIdealLatticeIsSelfDual
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
noncomputable section
open GlobalTheory GlobalTheory.SkewLatSD
variable (D : D7)
local notation "FI" => FractionalIdeal (𝓞 D.host.E)⁰ D.host.E

theorem P2M_GlobalTheory_SkewLatSD_star_eq_conj__d77ee350c006 (x : D.host.E) : (letI := D.host.cmStar; star x) = D.host.conj x := by sorry

alias «GlobalTheory».«SkewLatSD».«star_eq_conj'» := P2M_GlobalTheory_SkewLatSD_star_eq_conj__d77ee350c006
