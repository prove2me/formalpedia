-- Prove2me | Theorems.hex_a5.hex_8e.Thm_Formalism_L2_G_Model_mem_tens_nabla
-- name    : Formalism.L2.G.Model.mem_tens_nabla
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:00:51.800817+00:00
-- url     : https://prove2.me/theorems/a58e6ed2-80c3-5db0-b881-5e225b8d3f62
-- title:
--   Model: mem tens nabla
-- statement:
--   The Model construction uses the mem tens nabla property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L153-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L153-L158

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

theorem Formalism.L2.G.Model.mem_tens_nabla (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] (m : ℕ) (hm : 1 ≤ m)
    (vec : S → Bool) (d : S → ℕ) (g : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : ∀ s, IsUnit (g s).det)
    (x : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) :
    x ∈ tensorLat O Kf (fun s => nablaLTw O Kf m (letterWt m (d s) (vec s)) (g s)) ↔
      ∃ F ∈ Pol O (m + 1) d, x = Th0 Kf m vec (Lin (fun s => Aa (vec s) (g s)⁻¹) (map (algebraMap O Kf) F)) := by sorry
