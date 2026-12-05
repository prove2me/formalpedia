-- Prove2me | Theorems.hex_9f.hex_b8.Thm_Formalism_L2_G_Model_mem_nablaLTw_letter
-- name    : Formalism.L2.G.Model.mem_nablaLTw_letter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:32:48.121456+00:00
-- url     : https://prove2.me/theorems/9fb80bcd-4aa3-44c2-831e-fa01cd6ee60d
-- title:
--   Model: mem nabla LTw letter
-- statement:
--   The Model construction uses the mem nabla LTw letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L63-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L63-L89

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

theorem Formalism.L2.G.Model.mem_nablaLTw_letter (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] (m : ℕ) (hm : 1 ≤ m)
    (d : ℕ) (vec : Bool) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : IsUnit g.det)
    (x : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) :
    x ∈ nablaLTw O Kf m (letterWt m d vec) g ↔
      ∃ P ∈ Hd O (m + 1) d, x = theta Kf m vec (lin (Aa vec g⁻¹) (map (algebraMap O Kf) P)) := by sorry
