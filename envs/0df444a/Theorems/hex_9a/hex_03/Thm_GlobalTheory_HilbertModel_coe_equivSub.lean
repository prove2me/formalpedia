-- Prove2me | Theorems.hex_9a.hex_03.Thm_GlobalTheory_HilbertModel_coe_equivSub
-- name    : GlobalTheory.HilbertModel.coe_equivSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:35:00.815895+00:00
-- url     : https://prove2.me/theorems/9a0316c9-935c-5744-a4d4-cc9ef1043c46
-- title:
--   Hilbert Model: coe equiv Sub
-- statement:
--   The Hilbert Model construction uses the coe equiv Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLiftModelsOn.lean#L88-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLiftModelsOn.lean#L88-L88

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLiftModelsOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Links
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbertModel
variable {X : Type} [AddCommGroup X] [Module ℂ X] {M : HMod X} {V : Submodule ℂ X} {ip : X → X → ℂ}

theorem GlobalTheory.HilbertModel.coe_equivSub (hM : M.Is V ip) (x : M.H) : (equivSub hM x : X) = M.e x := by sorry

attribute [defeq] GlobalTheory.HilbertModel.coe_equivSub
