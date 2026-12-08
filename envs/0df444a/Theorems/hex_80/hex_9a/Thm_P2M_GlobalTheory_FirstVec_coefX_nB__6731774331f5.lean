-- Prove2me | Theorems.hex_80.hex_9a.Thm_P2M_GlobalTheory_FirstVec_coefX_nB__6731774331f5
-- name    : P2M_GlobalTheory_FirstVec_coefX_nB__6731774331f5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:53:09.134627+00:00
-- url     : https://prove2.me/theorems/809a92a5-099d-5ae0-85c7-1eae947feccd
-- title:
--   P2 M Global Theory First Vec coef X n B  6731774331f5: P2 M Global Theory First Vec coef X n B  6731774331f5
-- statement:
--   The P2 M Global Theory First Vec coef X n B  6731774331f5 construction uses the P2 M Global Theory First Vec coef X n B  6731774331f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqOfPsiE.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqOfPsiE.lean#L98-L105

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_02.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjBesselCharacterIsUnfoldingThetaFunctionOfGra
import Definitions.hex_85.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqOfPsiE
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.FirstVec
variable {D : D7} {S S₀ S₀' : HSp D}
variable {ρ : ℕ} (d : HypDec S S₀ ρ) (d' : HypDec S S₀' ρ) {z : Fin S₀.rank → D.host.E} {z' : Fin S₀'.rank → D.host.E}

theorem P2M_GlobalTheory_FirstVec_coefX_nB__6731774331f5 (hz : d.i₀ *ᵥ z = d'.i₀ *ᵥ z') (b : Mx D ρ S₀'.rank) :
    coefX d z (d'.nB b) = (d.pX ⬝ d'.jX) *ᵥ (b *ᵥ ratV z') := by sorry

alias «GlobalTheory».«FirstVec».«coefX_nB'» := P2M_GlobalTheory_FirstVec_coefX_nB__6731774331f5
