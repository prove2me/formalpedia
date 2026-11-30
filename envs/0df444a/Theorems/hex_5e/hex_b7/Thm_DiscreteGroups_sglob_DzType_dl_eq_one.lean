-- Prove2me | Theorems.hex_5e.hex_b7.Thm_DiscreteGroups_sglob_DzType_dl_eq_one
-- name    : DiscreteGroups.sglob.DzType.dl_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:47.735762+00:00
-- url     : https://prove2.me/theorems/5eb7062d-4c1a-4901-8985-0d429db0b696
-- title:
--   Dz Type: dl eq one
-- statement:
--   The Dz Type construction uses the dl eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenVec.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenVec.lean#L25-L35

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenDefs
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_ae.hex_50.Def_Development_DiscreteGroups_GlobalIrreducibility_ValuationUnitriLt
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem DiscreteGroups.sglob.DzType.dl_eq_one {q : parab k (eOne m)} (hq : ∀ a, valuation k (((q : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1) :
    dl q = 1 := by sorry
