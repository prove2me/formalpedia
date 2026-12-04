-- Prove2me | Theorems.hex_81.hex_b7.Thm_GroundTheory_Global_Elliptic_exists_isGalois_le
-- name    : GroundTheory.Global.Elliptic.exists_isGalois_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:16:23.370707+00:00
-- url     : https://prove2.me/theorems/81b7b664-424d-551f-994e-65bb62c353d4
-- title:
--   Elliptic: exists is Galois le
-- statement:
--   The Elliptic construction uses the exists is Galois le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassFieldModels.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassFieldModels.lean#L14-L27

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
open scoped nonZeroDivisors

theorem GroundTheory.Global.Elliptic.exists_isGalois_le {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω]
    [Algebra F Ω] (M : IntermediateField F Ω) [FiniteDimensional F M] :
    ∃ L : IntermediateField F Ω, M ≤ L ∧ FiniteDimensional F L ∧ IsGalois F L := by sorry
