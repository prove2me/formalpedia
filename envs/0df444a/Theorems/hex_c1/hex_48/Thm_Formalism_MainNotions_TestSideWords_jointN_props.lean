-- Prove2me | Theorems.hex_c1.hex_48.Thm_Formalism_MainNotions_TestSideWords_jointN_props
-- name    : Formalism.MainNotions.TestSideWords.jointN_props
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:17:16.856335+00:00
-- url     : https://prove2.me/theorems/c14879f9-1013-5733-9174-1eeeb851422c
-- title:
--   Test Side Words: joint N props
-- statement:
--   The Test Side Words construction uses the joint N props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L139-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/JointEIntList.lean#L139-L156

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

theorem Formalism.MainNotions.TestSideWords.jointN_props {n' : ℕ} (S : UniformizedDVR p O) (hR : AdmissibleDVR p n' O) (ka : NIdx Dt → Fin K → ℤ) :
    IsJProj (normE p K Dt) {ka} (jointE (eeN D K Dt) ka) ∧
    (∀ F G, fock (jointE (eeN D K Dt) ka F) G = fock F (jointE (eeN D K Dt) ka G)) ∧
    (∀ (d : TL J Dt.nL r → ℕ), ∀ F ∈ Pol (KK O) K d, jointE (eeN D K Dt) ka F ∈ Pol (KK O) K d) ∧
    ∀ F i, jointE (eeN D K Dt) ka F ∈ isoSub (normE p K Dt i) (ka i) := by sorry
