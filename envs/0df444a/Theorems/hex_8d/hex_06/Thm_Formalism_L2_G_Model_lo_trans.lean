-- Prove2me | Theorems.hex_8d.hex_06.Thm_Formalism_L2_G_Model_lo_trans
-- name    : Formalism.L2.G.Model.lo_trans
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:12:22.357555+00:00
-- url     : https://prove2.me/theorems/8d06f4ed-96c9-5c94-88c0-fefe3e7e991c
-- title:
--   Model: lo trans
-- statement:
--   The Model construction uses the lo trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L279-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L279-L297

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems MvPolynomial Formalism.G0
variable {p : ℕ}

theorem Formalism.L2.G.Model.lo_trans {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
    (L L1 : Submodule W (Fin k → Qq)) (hL : IsLattice W L) (hL1 : IsLattice W L1) :
    ∃ A : GL (Fin k) Qq, L1 = L.map (nt_phi W A) := by sorry
