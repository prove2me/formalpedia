-- Prove2me | Theorems.hex_7a.hex_80.Thm_P2M_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_projections__1c5667755d89
-- name    : P2M_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_projections__1c5667755d89
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:58:50.683718+00:00
-- url     : https://prove2.me/theorems/7a80db55-271b-5f61-966c-256bc1e4d9ba
-- title:
--   P2 M Formalism L2 Formal Series Bounds valuation eq pair of projections  1c5667755d89: P2 M Formalism L2 Formal Series Bounds valuation eq pair of projections  1c5667755d89
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds valuation eq pair of projections  1c5667755d89 construction uses the P2 M Formalism L2 Formal Series Bounds valuation eq pair of projections  1c5667755d89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearCoeffExponentialEqIte.lean#L152-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearCoeffExponentialEqIte.lean#L152-L157

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj

theorem P2M_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_projections__1c5667755d89 {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ}
    [NeZero d] {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
    (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) (H : ∀ o, (Y.raw (p o)).Hyps V)
    (Ls : LetSys C dd) (n : ℕ) (hK : KillSt Y p) (hP : ∀ o, ProjSt Y (p o))
    (hT : ∀ o, RawChart.TCoordSt (H o).cartH) : ValEqPSt Y p H Ls n := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«valuation_eq_pair_of_projections'» := P2M_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_projections__1c5667755d89
