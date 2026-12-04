-- Prove2me | Theorems.hex_55.hex_a1.Thm_Formalism_L2_exists_tied_choice
-- name    : Formalism.L2.exists_tied_choice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:46.069154+00:00
-- url     : https://prove2.me/theorems/55a1020a-3b99-5c69-8f9a-785784bce8e9
-- title:
--   L2: exists tied choice
-- statement:
--   The L2 construction uses the exists tied choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L314-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L314-L328

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}

theorem Formalism.L2.exists_tied_choice (D : D7) (I : TwIn D) (Av : TwAv D) (twI : D.what₂.places.Pl → D.ntw.Tw)
    (sd : D.what₂.places.Pl → Bool) :
    ∃ (Q : D.what₂.places.Pl → Finset (PlE D.host)) (k' : D.what₂.places.Pl → ℕ)
      (psi' : ∀ w, D.ntw.RCG (twI w) (Q w) →* (D.ntw.Ok (twI w) (k' w))ˣ),
      (∀ w w', twI w' = twI w →
        twPack D (twI w') (sd w') (Q w') (k' w') (psi' w') = twPack D (twI w) (sd w) (Q w) (k' w) (psi' w)) ∧
      ∀ w, ExpHyp D I (twI w) → ExpGood D I (avD D Av (twI w)) (twI w) ⟨Q w, k' w, BlochKatoReduction.Gen.psiAt (sd w) (psi' w)⟩ := by sorry
