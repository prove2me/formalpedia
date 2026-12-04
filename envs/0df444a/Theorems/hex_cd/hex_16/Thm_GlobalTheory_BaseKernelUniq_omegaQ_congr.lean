-- Prove2me | Theorems.hex_cd.hex_16.Thm_GlobalTheory_BaseKernelUniq_omegaQ_congr
-- name    : GlobalTheory.BaseKernelUniq.omegaQ_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:38:40.545265+00:00
-- url     : https://prove2.me/theorems/cd16a67a-2a15-51c8-992b-6fb0e6c3082f
-- title:
--   Base Kernel Uniq: omega Q congr
-- statement:
--   The Base Kernel Uniq construction uses the omega Q congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseThetaKernelSeriesUnique.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseThetaKernelSeriesUnique.lean#L44-L50

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsThetaFunOOfThetaAt
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
import Definitions.hex_8b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaKernelSeriesUnique
import Theorems.hex_6b.hex_d3.Thm_GlobalTheory_PlaceDatum_omegaQ_congr
import Theorems.hex_7c.hex_e0.Thm_GlobalTheory_PlaceVec_omegaQ_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open GlobalTheory GlobalTheory.BaseKernelUniq
variable {D : D7}

theorem GlobalTheory.BaseKernelUniq.omegaQ_congr {a b : ℕ} {Q : Finset (Pl D.host.E)} {ξ ξ' : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
    (hξ : ∀ PP ∈ Q, ξ PP = ξ' PP) (r : ℕ) (k : ℤ) (y : ∀ PP : Pl D.host.E, Matrix (Fin b) (Fin a) (kP PP)) :
    omegaQ Q r ξ k y = omegaQ Q r ξ' k y := by sorry
