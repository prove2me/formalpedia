-- Prove2me | Theorems.hex_9c.hex_cf.Thm_UpperTheory_V_Fr_preconnected_rank_three
-- name    : UpperTheory.V.Fr.preconnected_rank_three
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:58:55.415174+00:00
-- url     : https://prove2.me/theorems/9ccfe2b5-7eae-561c-9485-59005ce37a5c
-- title:
--   Fr: preconnected rank three
-- statement:
--   The Fr construction uses the preconnected rank three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ExistsNonzeroLowCocycle.lean#L144-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ExistsNonzeroLowCocycle.lean#L144-L194

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_7e.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_StrSMul
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_9d.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ExistsMemStrSNeZeroOfFrameOk
import Definitions.hex_e7.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ExistsLocallyConstantTwistedCocycleNeZeroOfFrameOk
import Definitions.hex_d1.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LowerTriangularConjAntidiag
import Definitions.hex_ad.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_OneAddMaximalIdealSubsetUnits
import Definitions.hex_86.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SmoothHomWeightSumNeg
import Definitions.hex_fd.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SmoothCharacterExtendsToOpenSubgroup
import Definitions.hex_56.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_SmoothDualExact
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ExistsNonzeroLowCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.preconnected_rank_three :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ}, F.Ok C₀ → ∀ S : Space O F 3, S.BB.Nonempty ∧ IsPreconnected S.BB ∧ S.BB ⊆ closure (S.BB \ {p | S.u.ee ≤ p.asIdeal}) := by sorry
