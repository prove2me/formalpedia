-- Prove2me | Theorems.hex_8f.hex_aa.Thm_Formalism_L2_G_Pend_alg_det_tw
-- name    : Formalism.L2.G.Pend.alg_det_tw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:11.464133+00:00
-- url     : https://prove2.me/theorems/8faa74d2-0001-4d6f-ac21-51e820aefd4b
-- title:
--   Pend: alg det tw
-- statement:
--   The Pend construction uses the alg det tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L825-L827
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L825-L827

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.alg_det_tw {n : Type} [Fintype n] [DecidableEq n] (v : X.Pl) (s : Fin (X.G.P.n' v)) (M : Matrix n n (X.G.P.Qq v)) :
    algebraMap X.G.Kf Kc (M.map fun x => X.G.P.ι v ((X.G.P.σ v ^ s.val) x)).det = tw X Kc v s M.det := by sorry
