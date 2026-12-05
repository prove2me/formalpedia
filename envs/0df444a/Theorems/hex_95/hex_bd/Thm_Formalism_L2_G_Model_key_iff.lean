-- Prove2me | Theorems.hex_95.hex_bd.Thm_Formalism_L2_G_Model_key_iff
-- name    : Formalism.L2.G.Model.key_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:46:52.301212+00:00
-- url     : https://prove2.me/theorems/95bd87b9-6fca-5885-8d41-6741458d1a3c
-- title:
--   Model: key iff
-- statement:
--   The Model construction uses the key iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L192-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L192-L217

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

theorem Formalism.L2.G.Model.key_iff (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] (m : ℕ) (hm : 1 ≤ m)
    (vec : S → Bool) (d : S → ℕ) (h M : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf)
    (hM : ∀ s, IsUnit (M s).det) (c : Kf) (F : MvPolynomial (S × Fin (m + 1)) Kf) (hF : F ∈ Pol Kf (m + 1) d) :
    (∃ y ∈ tensorLat O Kf (fun s => nablaLTw O Kf m (letterWt m (d s) (vec s)) (M s)),
      Th0 Kf m vec (Lin (fun s => Aa (vec s) (h s)⁻¹) F) = c • y) ↔
    ∃ G ∈ Pol O (m + 1) d, Lin (fun s => Aa (vec s) (h s)⁻¹ * Aa (vec s) (M s)) F =
      c • map (algebraMap O Kf) G := by sorry
