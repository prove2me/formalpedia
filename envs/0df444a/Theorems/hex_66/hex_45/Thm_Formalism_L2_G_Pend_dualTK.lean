-- Prove2me | Theorems.hex_66.hex_45.Thm_Formalism_L2_G_Pend_dualTK
-- name    : Formalism.L2.G.Pend.dualTK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:35.019564+00:00
-- url     : https://prove2.me/theorems/66452f39-090f-5350-b9c1-3c38d7017002
-- title:
--   Pend: dual TK
-- statement:
--   The Pend construction uses the dual TK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L350-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SubstZOfXCoordZA.lean#L350-L356

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')

theorem Formalism.L2.G.Pend.dualTK {n' : ℕ} (B : OmBasis p n') (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] (he : Even n') (ε : ℕ)
    (hε : ε < 2) (P : Fin n' → Prop) [DecidablePred P] (hP : ∀ s, P s ↔ s.val % 2 = ε) (r r' : Fin (n' / 2)) :
    ∑ s ∈ univ.filter P, algebraMap (K0 p) Kc (algebraMap (WW p) (K0 p) ((sigW p)^[s.val] (B.om r))) *
      algebraMap (K0 p) Kc (algebraMap (WW p) (K0 p) ((sigW p)^[s.val] (B.omS r'))) = if r = r' then 1 else 0 := by sorry
