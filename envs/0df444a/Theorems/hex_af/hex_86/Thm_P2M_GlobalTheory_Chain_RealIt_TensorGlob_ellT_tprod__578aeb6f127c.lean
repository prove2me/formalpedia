-- Prove2me | Theorems.hex_af.hex_86.Thm_P2M_GlobalTheory_Chain_RealIt_TensorGlob_ellT_tprod__578aeb6f127c
-- name    : P2M_GlobalTheory_Chain_RealIt_TensorGlob_ellT_tprod__578aeb6f127c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:16:01.146541+00:00
-- url     : https://prove2.me/theorems/af863525-b45d-5067-86e7-520f1465d51e
-- title:
--   P2 M Global Theory Chain Real It Tensor Glob ell T tprod  578aeb6f127c: P2 M Global Theory Chain Real It Tensor Glob ell T tprod  578aeb6f127c
-- statement:
--   The P2 M Global Theory Chain Real It Tensor Glob ell T tprod  578aeb6f127c construction uses the P2 M Global Theory Chain Real It Tensor Glob ell T tprod  578aeb6f127c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalFockIntertwinerTensorRealPlaces.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalFockIntertwinerTensorRealPlaces.lean#L60-L64

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalFockIntertwinerTensorRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.TensorGlob
variable {D : D7}
variable {V : HSp D} {S : D.what₂.Tau → SPar}

theorem P2M_GlobalTheory_Chain_RealIt_TensorGlob_ellT_tprod__578aeb6f127c (M : DSModel V S) (w v : ∀ τ, M.H τ) :
    ellT M w (PiTensorProduct.tprod ℂ v) = ∏ τ, ⟪w τ, v τ⟫_ℂ := by sorry

alias «GlobalTheory».«Chain».«RealIt».«TensorGlob».«ellT_tprod'» := P2M_GlobalTheory_Chain_RealIt_TensorGlob_ellT_tprod__578aeb6f127c
