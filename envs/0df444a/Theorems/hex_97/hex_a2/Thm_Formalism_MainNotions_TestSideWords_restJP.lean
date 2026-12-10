-- Prove2me | Theorems.hex_97.hex_a2.Thm_Formalism_MainNotions_TestSideWords_restJP
-- name    : Formalism.MainNotions.TestSideWords.restJP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:33:56.717906+00:00
-- url     : https://prove2.me/theorems/97a2e4ab-4145-5428-881e-cb1917c8c0c4
-- title:
--   Test Side Words: rest JP
-- statement:
--   The Test Side Words construction uses the rest JP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L303-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L303-L323

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable (D : Formalism.BasicNotions.D7) {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
  [NeZero J] [NeZero r] (K : ℕ) [NeZero K] [CharZero (KK O)] (Dt : SignedChainData p O r J)
include D

theorem Formalism.MainNotions.TestSideWords.restJP {n' : ℕ} (S : UniformizedDVR p O) (hR : AdmissibleDVR p n' O) (dNo : TL J Dt.nL r → ℕ)
    (y : MvPolynomial (TL J Dt.nL r × Fin K) (KK O)) :
    ∃ (ka : ZMod J → ℕ → Fin K → ℤ) (e : Module.End (KK O) (MvPolynomial (TL J Dt.nL r × Fin K) (KK O))),
      IsJProj (normE p K Dt) {fun i => ka i.1 i.2.val} e ∧ vBB (O := O) p (e y) ≤ vBB (O := O) p y ∧
      (∀ F G, fock (e F) G = fock F (e G)) ∧
      (∀ F ∈ Pol (KK O) K dNo, e F ∈ Pol (KK O) K dNo ∧
        (InBB (O := O) p F → InBB (O := O) p (((p : KK O) ^ (∑ i : Σ j, Fin (Dt.nL j + r + 1),
          N0 K * Nat.log p (2 * degIn dNo (NSet Dt.nL i.1 i.2.val) + K - 1))) • e F))) ∧
      ∀ F i, e F ∈ isoSub (normE p K Dt i) (ka i.1 i.2.val) := by sorry
