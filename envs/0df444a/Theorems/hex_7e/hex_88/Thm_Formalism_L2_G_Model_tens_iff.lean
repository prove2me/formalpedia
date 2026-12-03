-- Prove2me | Theorems.hex_7e.hex_88.Thm_Formalism_L2_G_Model_tens_iff
-- name    : Formalism.L2.G.Model.tens_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:46:41.12945+00:00
-- url     : https://prove2.me/theorems/7e8871cd-a750-54e0-9a9d-49e09802988c
-- title:
--   Model: tens iff
-- statement:
--   The Model construction uses the tens iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L103-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L103-L151

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.L2.G.Model.tens_iff (R K : Type) [CommRing R] [CommRing K] [Algebra R K] (m : ℕ) (vec : S → Bool) (d : S → ℕ)
    (N : S → Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (M : S → Submodule R (MvPolynomial (Fin (m + 1) × Fin (m + 1)) K))
    (hM : ∀ s x, x ∈ M s ↔ ∃ P ∈ Hd R (m + 1) (d s),
      x = theta K m (vec s) (lin (N s) (map (algebraMap R K) P)))
    (x : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) K) :
    x ∈ tensorLat R K M ↔
      ∃ F ∈ Pol R (m + 1) d, x = Th0 K m vec (Lin N (map (algebraMap R K) F)) := by sorry
