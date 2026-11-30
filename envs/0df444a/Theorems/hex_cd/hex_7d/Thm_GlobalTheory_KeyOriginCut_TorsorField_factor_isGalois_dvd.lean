-- Prove2me | Theorems.hex_cd.hex_7d.Thm_GlobalTheory_KeyOriginCut_TorsorField_factor_isGalois_dvd
-- name    : GlobalTheory.KeyOriginCut.TorsorField.factor_isGalois_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:47:08.617909+00:00
-- url     : https://prove2.me/theorems/cd7d562a-4683-5438-b064-21467f82c8e2
-- title:
--   Torsor Field: factor is Galois dvd
-- statement:
--   The Torsor Field construction uses the factor is Galois dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodTorsorFieldEqProdGalois.lean#L91-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodTorsorFieldEqProdGalois.lean#L91-L166

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_ba.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairSplitSum
import Definitions.hex_0d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorFieldEqProdGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginCut GlobalTheory.KeyOriginCut.TorsorField
variable {K M : Type} [Field K] [CommRing M] [Algebra K M] {q : ℕ}

theorem GlobalTheory.KeyOriginCut.TorsorField.factor_isGalois_dvd [NeZero q] {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (act : Multiplicative (ZMod q) →* (M ≃ₐ[K] M))
    (hbij : Function.Bijective (galMap act)) (π : M →ₐ[K] L) (hπ : Function.Surjective π) :
    IsGalois K L ∧ Module.finrank K L ∣ q := by sorry
