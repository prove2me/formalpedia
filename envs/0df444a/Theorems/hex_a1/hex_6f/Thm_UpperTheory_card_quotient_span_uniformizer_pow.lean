-- Prove2me | Theorems.hex_a1.hex_6f.Thm_UpperTheory_card_quotient_span_uniformizer_pow
-- name    : UpperTheory.card_quotient_span_uniformizer_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:42:55.795851+00:00
-- url     : https://prove2.me/theorems/a16fbb77-13a6-502e-91b4-c55d506fc3eb
-- title:
--   Upper Theory: card quotient span uniformizer pow
-- statement:
--   The Upper Theory construction uses the card quotient span uniformizer pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CardQuotientSpanUniformizerPow.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/CardQuotientSpanUniformizerPow.lean#L25-L37

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_ae.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CardQuotientSpanUniformizerPow
import Theorems.hex_92.hex_e6.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK

theorem UpperTheory.card_quotient_span_uniformizer_pow :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] (Δ τ : K), IsLoc O Δ → ∀ π : O, Irreducible π → ∀ n : ℕ, Nat.card (O ⧸ Ideal.span {π ^ n}) = Nat.card (IsLocalRing.ResidueField O) ^ n := by sorry
