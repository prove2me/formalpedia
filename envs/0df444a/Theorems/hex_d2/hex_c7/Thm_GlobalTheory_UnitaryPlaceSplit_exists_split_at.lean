-- Prove2me | Theorems.hex_d2.hex_c7.Thm_GlobalTheory_UnitaryPlaceSplit_exists_split_at
-- name    : GlobalTheory.UnitaryPlaceSplit.exists_split_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:36:46.519172+00:00
-- url     : https://prove2.me/theorems/d2c73099-4715-50fa-b9d5-5d8c9a390bc0
-- title:
--   Unitary Place Split: exists split at
-- statement:
--   The Unitary Place Split construction uses the exists split at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicPlaceDecomposition.lean#L48-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicPlaceDecomposition.lean#L48-L88

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory GlobalTheory.UnitaryPlaceSplit
open Matrix

theorem GlobalTheory.UnitaryPlaceSplit.exists_split_at (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (v : Pl F) (g : UA σ J) :
    ∃ g₁ g₂ : UA σ J, g = g₁ * g₂ ∧ At (evFin F v) (mat g₁ - 1) ∧
      ∀ u : AF F, At (evFin F v) u → u • (mat g₂ - 1) = 0 := by sorry
