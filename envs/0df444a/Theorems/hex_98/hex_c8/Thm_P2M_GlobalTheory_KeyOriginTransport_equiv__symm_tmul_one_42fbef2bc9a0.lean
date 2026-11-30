-- Prove2me | Theorems.hex_98.hex_c8.Thm_P2M_GlobalTheory_KeyOriginTransport_equiv__symm_tmul_one_42fbef2bc9a0
-- name    : P2M_GlobalTheory_KeyOriginTransport_equiv__symm_tmul_one_42fbef2bc9a0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:57.497146+00:00
-- url     : https://prove2.me/theorems/98c804ce-fc5b-5e96-8325-2acf68d3764b
-- title:
--   P2 M Global Theory Key Origin Transport equiv  symm tmul one 42fbef2bc9a0: P2 M Global Theory Key Origin Transport equiv  symm tmul one 42fbef2bc9a0
-- statement:
--   The P2 M Global Theory Key Origin Transport equiv  symm tmul one 42fbef2bc9a0 construction uses the P2 M Global Theory Key Origin Transport equiv  symm tmul one 42fbef2bc9a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapTmulOne.lean#L300-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapTmulOne.lean#L300-L303

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_a6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensor
import Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapTmulOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
variable {K K₁ B DA : Type} [CommRing K] [CommRing K₁] [CommRing B] [CommRing DA] [Algebra K K₁]
  [Algebra B DA] [Algebra B K₁] (γ : B →+* K) (hBK : algebraMap B K₁ = (algebraMap K K₁).comp γ)

theorem P2M_GlobalTheory_KeyOriginTransport_equiv__symm_tmul_one_42fbef2bc9a0 (a : K₁) :
    (equiv₂ γ hBK).symm (a ⊗ₜ[B] (1 : DA)) = a ⊗ₜ[K] (1 : BC γ DA) := by sorry

alias «GlobalTheory».«KeyOriginTransport».«equiv₂_symm_tmul_one» := P2M_GlobalTheory_KeyOriginTransport_equiv__symm_tmul_one_42fbef2bc9a0
